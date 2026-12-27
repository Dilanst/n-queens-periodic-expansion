import ReinasTasas.Cola

/-!
# Defecto físico y cancelación de momentos

La comparación se demuestra para cualquier truncación de lazos J y
cualquier grado de resto d. En el caso d = 4 sólo queda controlar la
media firmada del polinomio cúbico en el residuo y un momento de la
variación del determinante y la energía cuadrática.
-/

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {n t m J : ℕ}

/-- Parte no constante del polinomio de Taylor de grado menor que d, para d positivo. -/
def truncPaso (d : ℕ) (x : ℝ) : ℝ := (∑ j ∈ range d, x^j / j.factorial) - 1

theorem cubicoPaso (x : ℝ) : truncPaso 4 x = x + x^2/2 + x^3/6 := by
  norm_num [truncPaso, sum_range_succ, Nat.factorial]
  ring

theorem restoEscalarPaso (x : ℝ) (d : ℕ) :
    |Real.exp x - 1 - truncPaso d x| ≤ |x|^d * Real.exp |x| := by
  have hh := Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) d
  rw [truncPaso, sub_sub_sub_cancel_right]
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hh

theorem potenciaPaso {x y a B : ℝ} (d : ℕ) (h : |x-y| ≤ a) (hb : |y| ≤ B) :
    |Real.exp x - 1 - truncPaso d x| ≤
      2^d * (|y|^d + a^d) * Real.exp (B+a) := by
  have ha := (abs_nonneg _).trans h
  have hx : |x| ≤ |y|+a := by
    have h₁ := abs_add_le y (x-y)
    rw [show y + (x-y) = x by ring] at h₁
    exact h₁.trans (add_le_add le_rfl h)
  apply (restoEscalarPaso x d).trans
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (hx.trans (add_le_add hb le_rfl)))
    (Real.exp_pos _).le (by positivity)
  rcases le_total a |y| with hle|hle
  · have ht : |x| ≤ 2*|y| := by linarith only [hx,hle]
    apply (pow_le_pow_left₀ (abs_nonneg _) ht d).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have ht : |x| ≤ 2*a := by linarith only [hx,hle]
    apply (pow_le_pow_left₀ (abs_nonneg _) ht d).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

/-- En la parte firmada se mantiene la suma antes del valor absoluto. -/
theorem restoPonderadoPaso {ι : Type} (s : Finset ι) (q w y : ι → ℝ) (d : ℕ)
    {a B : ℝ} (hq : ∑ k ∈ s, q k = 1)
    (h : ∀ k ∈ s, 0 < q k ∧ |y k| ≤ B ∧ |w k - Real.log (q k) - y k| ≤ a) :
    |(∑ k ∈ s, Real.exp (w k)) - 1 -
      ∑ k ∈ s, q k * truncPaso d (w k - Real.log (q k))| ≤
      (2^d * Real.exp (B+a)) * ((∑ k ∈ s, q k * |y k|^d) + a^d) := by
  let x := fun k => w k - Real.log (q k)
  have he : (∑ k ∈ s, Real.exp (w k)) - 1 -
       (∑ k ∈ s, q k * truncPaso d (x k)) =
       ∑ k ∈ s, q k * (Real.exp (x k) - 1 - truncPaso d (x k)) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hq]
    have hi (k) (hk : k ∈ s) : q k * Real.exp (x k) = Real.exp (w k) := by
      unfold x
      rw [Real.exp_sub, Real.exp_log (h k hk).1,
        mul_div_cancel₀ _ (h k hk).1.ne']
    rw [sum_congr rfl hi]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k ∈ s, (2^d * Real.exp (B+a)) * (q k * |y k|^d + q k * a^d) := by
      apply sum_le_sum
      intro k hk
      obtain ⟨hk₁,hk₂,hk₃⟩ := h k hk
      rw [abs_mul, abs_of_pos hk₁]
      refine (mul_le_mul_of_nonneg_left (potenciaPaso d hk₃ hk₂) hk₁.le).trans_eq ?_
      ring
    _ = _ := by rw [← mul_sum,sum_add_distrib,← sum_mul,hq,one_mul]


/-- Peso de la celda elegida en la fila corriente. -/
def qPaso (π : OrdenFila n) (t : ℕ) (h : t < n) (z : Posicion n) (k : Fin n) : ℝ :=
  masaBethe n (vivas π t z) (cuatro (π ⟨t,h⟩) k)

/-- Logaritmo del cociente entre el factor físico y la masa de referencia. -/
def rPaso (J m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ) (h : t < n)
    (z : Posicion n) (k : Fin n) : ℝ :=
  P J m b ρ π (t+1) (coloca π t h z k) - P J m b ρ π t z -
    Real.log (qPaso π t h z k)

def localPaso (n : ℕ) (L : Finset ℕ) : ℝ :=
  -(Real.log (detPoisson n L / 2) / 2) -
    3/2 * casillasDos (inc n L) (puntoEscala n L 0)

def dPaso (π : OrdenFila n) (t : ℕ) (h : t < n) (z : Posicion n) (k : Fin n) : ℝ :=
  localPaso n (vivas π (t+1) (coloca π t h z k)) - localPaso n (vivas π t z)

theorem sinLazos (m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :
    P 0 m b ρ π t z = accion π t z + baseTorres (n-t) + localPaso n (vivas π t z) := by
  rw [P,fe_pot]
  simp [potencialMascara, accion, localPaso]
  ring

theorem torresPaso {b : ℝ} (hb : 0 < b) (ht : t+1 < n)
    (hm : b*(n:ℝ) ≤ ((n-t:ℕ):ℝ)) :
    |baseTorres (n-(t+1)) - baseTorres (n-t)| ≤ (1/b) / (n:ℝ) := by
  have hk : 0 < ((n-(t+1):ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
  have he : n-(t+1)+1 = n-t := by omega
  have hi := saltoTorres hk
  rw [he, abs_sub_comm, show ((n-(t+1):ℕ):ℝ) + 1 = ((n-t:ℕ):ℝ) by
    exact_mod_cast he] at hi
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_div]
  exact hi.trans (one_div_le_one_div_of_le (mul_pos hb hn) hm)

/-- La escala A/n no se supone para la acción ni para el fondo. El
término no perturbativo aislado es la diferencia de los dos valores
locales, sin lazos. Su cota B es uniforme también en la partición. -/
theorem insercionCero {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ A B ρ₀ : ℝ, 0 ≤ A ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n →
    ∀ z, ParcialLegal π t z → totalTC (Dfis m n) π t z < ρ →
      (∑ k ∈ columnas π t h z, qPaso π t h z k) = 1 ∧
      ∀ k ∈ columnas π t h z, 0 < qPaso π t h z k ∧
        |dPaso π t h z k| ≤ B ∧
        |rPaso 0 m b ρ π t h z k - dPaso π t h z k| ≤ A / (n:ℝ) := by
  obtain ⟨M,ι,γ,hM,hι,hγ,hγ1,hI⟩ :=
    interiorFisico Λlazos reconstruccionFisica cotaLazos
  obtain ⟨U,ρ₀,hρ₀,hI⟩ := hI 0 b hb hb1
  obtain ⟨ε,N₁,⟨C,N₂,hC,hε⟩,h₁⟩ := insercionReal hM hb hι hγ hγ1
  obtain ⟨N₃,h₃⟩ := corte hb hb1
  have hg : 0 < pleno ι γ := by unfold pleno; positivity
  obtain ⟨N₄,h₄⟩ := umbral (div_pos hM hb) hg
  let B := recargo 0 (M/b) (pleno ι γ) U
  refine ⟨14*C+1/b,2*B,ρ₀,by positivity,hρ₀,?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₀,hm⟩ := hI ρ hρ hρ'
  obtain ⟨N₅,h₅⟩ := saltoPequeno hρ
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨N₆,h₆⟩ := hm m hm'
  refine ⟨N₁+N₂+N₃+N₄+N₅+N₆,?_⟩
  intro n hn hp π t ht hs z hz hd
  obtain ⟨_,hl,hb'⟩ := h₃ n (by omega) hp
  have fijo (u : ℕ) (hu : u ≤ parada b n) (y : Posicion n) (hy : ParcialLegal π u y)
      (hδ : totalTC (Dfis m n) π u y < 2*ρ) :
      ReinasTrayecto.Perfil π u y (masaBethe n (vivas π u y)) M ι γ ∧
      |localPaso n (vivas π u y) - Real.log 2 / 2| ≤ B := by
    obtain ⟨hr,hf⟩ := h₆ n (by omega) hp π u hu y hy hδ
    have hq := ReinasDiscrepancia.reconstruyeTC hr
    have hx := extremo hM hb hι hγ hγ1 (h₄ n (by omega)) (hu.trans_lt hl) hy (hb' u hu) hq hf
    change |P 0 m b ρ π u y - accion π u y - baseTorres (n-u) - Real.log 2 / 2| ≤ B at hx
    rw [sinLazos] at hx
    refine ⟨hq,?_⟩
    convert hx using 2
    ring
  obtain ⟨hq,hp₀⟩ := fijo t hs.le z hz (by linarith only [hd,hρ])
  obtain ⟨he,hi⟩ := h₁ n (by omega) hp ht hz (hb' t hs.le) hq
  refine ⟨he,?_⟩
  intro k hk
  obtain ⟨hy,hy'⟩ := hija ht hz hd (h₅ n (by omega) hp) hk
  have hp₁ := (fijo _ hs _ hy hy').2
  refine ⟨hq.pos _ ((permiteViva π ht z k).mp hk),?_,?_⟩
  · unfold dPaso
    rw [abs_le] at hp₀ hp₁ ⊢
    constructor <;> linarith only [hp₀.1,hp₀.2,hp₁.1,hp₁.2]
  · have heps := (le_abs_self (ε n)).trans (hε n (by omega) hp)
    rw [pow_one] at heps
    have ha := hi k hk
    have ht' := torresPaso hb (lt_of_le_of_lt hs hl) (hb' t hs.le)
    unfold rPaso dPaso qPaso
    rw [sinLazos,sinLazos,add_div,mul_div_assoc]
    rw [abs_le] at ha ht' ⊢
    constructor <;> linarith only [ha.1,ha.2,ht'.1,ht'.2,heps]

/-- En toda truncación, los lazos aportan O(1/n) al logaritmo del
cociente. No se cambia la ley de referencia al pasar al hijo. -/
theorem insercionPaso (J : ℕ) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ A B ρ₀ : ℝ, 0 ≤ A ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n →
    ∀ z, ParcialLegal π t z → totalTC (Dfis m n) π t z < ρ →
      (∑ k ∈ columnas π t h z, qPaso π t h z k) = 1 ∧
      ∀ k ∈ columnas π t h z, 0 < qPaso π t h z k ∧
        |dPaso π t h z k| ≤ B ∧
        |rPaso J m b ρ π t h z k - dPaso π t h z k| ≤ A / (n:ℝ) := by
  obtain ⟨A,B,ρ₁,hA,hρ₁,h₁⟩ := insercionCero hb hb1
  obtain ⟨C,ρ₂,hC,hρ₂,h₂⟩ := cola hb hb1 (Nat.zero_le J)
  refine ⟨A+C+C,B,min ρ₁ ρ₂,by positivity,lt_min hρ₁ hρ₂,?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₁,hm₁⟩ := h₁ ρ hρ (hρ'.trans (min_le_left _ _))
  obtain ⟨m₂,hm₂⟩ := h₂ ρ hρ (hρ'.trans (min_le_right _ _))
  obtain ⟨N₃,h₃⟩ := saltoPequeno hρ
  refine ⟨max m₁ m₂,?_⟩
  intro m hm
  obtain ⟨N₁,hN₁⟩ := hm₁ m (le_of_max_le_left hm)
  obtain ⟨N₂,hN₂⟩ := hm₂ m (le_of_max_le_right hm)
  refine ⟨N₁+N₂+N₃,?_⟩
  intro n hn hp π t ht hs z hz hd
  obtain ⟨he,hi⟩ := hN₁ n (by omega) hp π t ht hs z hz hd
  have hc := hN₂ n (by omega) hp π
  have h₀ := hc t hs.le z hz (by linarith only [hd,hρ])
  refine ⟨he,?_⟩
  intro k hk
  obtain ⟨hy,hy'⟩ := hija ht hz hd (h₃ n (by omega) hp) hk
  have h₁' := hc _ hs _ hy hy'
  obtain ⟨hq,hd',hr⟩ := hi k hk
  refine ⟨hq,hd',?_⟩
  simp only [zero_add,pow_one] at h₀ h₁'
  unfold rPaso at hr ⊢
  rw [add_div,add_div]
  rw [abs_le] at h₀ h₁' hr ⊢
  constructor <;> linarith only [h₀.1,h₀.2,h₁'.1,h₁'.2,hr.1,hr.2]


def firmadoPaso (d J m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ) (h : t < n)
    (z : Posicion n) : ℝ :=
  ∑ k ∈ columnas π t h z, qPaso π t h z k * truncPaso d (rPaso J m b ρ π t h z k)

def momentoLocalPaso (d : ℕ) (π : OrdenFila n) (t : ℕ) (h : t < n)
    (z : Posicion n) : ℝ :=
  ∑ k ∈ columnas π t h z, qPaso π t h z k * |dPaso π t h z k|^d

/-- En esta forma no hay exponenciales del potencial. -/
theorem firmadoCuatro (J m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ)
    (h : t < n) (z : Posicion n) :
    firmadoPaso 4 J m b ρ π t h z =
    ∑ k ∈ columnas π t h z, qPaso π t h z k *
      (let x := rPaso J m b ρ π t h z k
       x + x^2/2 + x^3/6) := by
  simp only [firmadoPaso,cubicoPaso]

/-- Estimación sin hipótesis de cancelación. Las constantes se eligen
antes que el radio y la partición. No se exige que los prefijos de la
posición estén dentro del tubo. -/
theorem comparacionPaso (J d : ℕ) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ K A ρ₀ : ℝ, 0 ≤ K ∧ 0 ≤ A ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n →
    ∀ z, ParcialLegal π t z → totalTC (Dfis m n) π t z < ρ →
      |fila J m b ρ π t h z - 1 - firmadoPaso d J m b ρ π t h z| ≤
      K * (momentoLocalPaso d π t h z + A/(n:ℝ)^d) := by
  obtain ⟨A,B,ρ₀,hA,hρ₀,h₀⟩ := insercionPaso J hb hb1
  refine ⟨2^d * Real.exp (B+A), A^d,ρ₀,by positivity,by positivity,hρ₀,?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₀,hm₀⟩ := h₀ ρ hρ hρ'
  refine ⟨m₀,?_⟩
  intro m hm
  obtain ⟨N,hN⟩ := hm₀ m hm
  refine ⟨N,?_⟩
  intro n hn hp π t ht hs z hz hd
  obtain ⟨he,hi⟩ := hN n hn hp π t ht hs z hz hd
  let w := fun k => P J m b ρ π (t+1) (coloca π t ht z k) - P J m b ρ π t z
  have hq := restoPonderadoPaso (columnas π t ht z) (qPaso π t ht z) w
    (dPaso π t ht z) d (a := A/n) (B := B) he hi
  have hu : A/(n:ℝ) ≤ A := div_le_self hA (by exact_mod_cast hp)
  rw [div_pow] at hq
  apply hq.trans
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (add_le_add le_rfl hu)) (by positivity)) ?_
  exact add_nonneg (sum_nonneg fun k hk =>
    mul_nonneg (hi k hk).1.le (by positivity)) (by positivity)

/-- Dos comparaciones locales por demostrar para el potencial fijo.
El momento cuarto sólo involucra el cambio del determinante y de la
suma de cuadrados de Poisson, con pesos de Bethe del padre. -/
def MomentosPaso (J : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
        totalTC (Dfis m n) π t z < ρ →
        |firmadoPaso 4 J m b ρ π t h z| ≤ C / (n:ℝ)^4 ∧
        momentoLocalPaso 4 π t h z ≤ C / (n:ℝ)^4

theorem filaCuarta {J : ℕ} (h : MomentosPaso J) : FilaCuarta J := by
  intro b hb hb1
  obtain ⟨K,A,ρ₁,hK,hA,hρ₁,h₁⟩ := comparacionPaso J 4 hb hb1
  obtain ⟨ρ₂,hρ₂,h₂⟩ := h b hb hb1
  refine ⟨min ρ₁ ρ₂,lt_min hρ₁ hρ₂,?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₁,hm₁⟩ := h₁ ρ hρ (hρ'.trans (min_le_left _ _))
  obtain ⟨m₂,hm₂⟩ := h₂ ρ hρ (hρ'.trans (min_le_right _ _))
  refine ⟨max m₁ m₂,?_⟩
  intro m hm
  obtain ⟨N₁,hN₁⟩ := hm₁ m (le_of_max_le_left hm)
  obtain ⟨C,hC,N₂,hN₂⟩ := hm₂ m (le_of_max_le_right hm)
  refine ⟨K*(C+A)+C,by positivity,N₁+N₂,?_⟩
  intro n hn hp π t ht hs z hz hh hd
  have hr := hN₁ n (by omega) hp π t ht hs z hz hd
  obtain ⟨hc,hf⟩ := hN₂ n (by omega) hp π t ht hs z hz hh hd
  have he := hr.trans (mul_le_mul_of_nonneg_left (add_le_add hf le_rfl) hK)
  rw [← add_div,← mul_div_assoc] at he
  rw [add_div]
  rw [abs_le] at he hc ⊢
  constructor <;> linarith only [he.1,he.2,hc.1,hc.2]

end
end ReinasTasas

