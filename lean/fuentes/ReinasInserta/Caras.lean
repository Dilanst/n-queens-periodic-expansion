import ReinasInserta.Extraccion
import ReinasInserta.Discos

namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000


/-- Control bilateral sin tomar el logaritmo de una masa que podría ser cero. -/
def Encierra (Z P e : ℝ) := Real.exp (P-e) ≤ Z ∧ Z ≤ Real.exp (P+e)

theorem encierraIff {Z P e : ℝ} :
    Encierra Z P e ↔ 0 < Z ∧ |Real.log Z-P| ≤ e := by
  unfold Encierra
  constructor
  · intro h
    have hz := lt_of_lt_of_le (Real.exp_pos _) h.1
    refine ⟨hz,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith only [(Real.le_log_iff_exp_le hz).mpr h.1]
    · linarith only [(Real.log_le_iff_le_exp hz).mpr h.2]
  · rintro ⟨hz,he⟩
    rw [abs_le] at he
    rw [← Real.le_log_iff_exp_le hz, ← Real.log_le_iff_le_exp hz]
    constructor <;> linarith

theorem filaExp {x a : ℝ} (ha : a ≤ 1/2) (hx : |x-1| ≤ a) :
    Real.exp (-(2*a)) ≤ x ∧ x ≤ Real.exp (2*a) := by
  have ha' := le_trans (abs_nonneg _) hx
  rw [abs_le] at hx
  have hx' : 0 < x := by linarith
  have hu : x⁻¹ ≤ 1+2*a := by
    apply (inv_le_iff_one_le_mul₀ hx').mpr
    nlinarith [mul_nonneg (show 0 ≤ 2*a by positivity) (show 0 ≤ x-1+a by linarith)]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx')
  rw [Real.log_inv] at h
  rw [← Real.le_log_iff_exp_le hx',← Real.log_le_iff_le_exp hx']
  constructor <;> linarith [Real.log_le_sub_one_of_pos hx']

/-- Z es la suma de las masas de los hijos con los mismos pesos que en
la fila del potencial. Los hijos de peso cero no requieren una prueba. -/
theorem filaBilateral {ι : Type} (s : Finset ι) (w z p : ι → ℝ) {P a e : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : a ≤ 1/2) (hf : |(∑ i ∈ s, w i * Real.exp (p i-P))-1| ≤ a)
    (hi : ∀ i ∈ s, 0 < w i → Encierra (z i) (p i) e) :
    Encierra (∑ i ∈ s, w i*z i) P (e+2*a) := by
  obtain ⟨h₁,h₂⟩ := filaExp ha hf
  have hm (i) (h : i ∈ s) :
      w i * Real.exp (p i-e) ≤ w i*z i ∧ w i*z i ≤ w i * Real.exp (p i+e) := by
    rcases (hw i h).eq_or_lt with h0|h0
    · simp [← h0]
    exact ⟨mul_le_mul_of_nonneg_left (hi i h h0).1 h0.le,
      mul_le_mul_of_nonneg_left (hi i h h0).2 h0.le⟩
  constructor
  · calc
      _ = Real.exp (-(2*a)) * Real.exp (P-e) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
      _ = ∑ i ∈ s, w i * Real.exp (p i-e) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_assoc,← Real.exp_add,show p i-P+(P-e)=p i-e by ring]
      _ ≤ _ := sum_le_sum fun i h => (hm i h).1
  · calc
      _ ≤ ∑ i ∈ s, w i * Real.exp (p i+e) := sum_le_sum fun i h => (hm i h).2
      _ = (∑ i ∈ s, w i * Real.exp (p i-P)) * Real.exp (P+e) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_assoc,← Real.exp_add,show p i-P+(P+e)=p i+e by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Árbol finito de una cara activa. La profundidad h es una cota,
y las hojas pueden aparecer en cualquier nivel. -/
inductive Cara (a l : ℝ) : ℕ → ℝ → ℝ → Prop where
  | hoja {h : ℕ} {Z P : ℝ} (hZ : Encierra Z P l) : Cara a l h Z P
  | fila {h : ℕ} {ι : Type} (s : Finset ι) (w z p : ι → ℝ) (P : ℝ)
      (hw : ∀ i ∈ s, 0 ≤ w i)
      (hf : |(∑ i ∈ s, w i * Real.exp (p i-P))-1| ≤ a)
      (hijos : ∀ i ∈ s, 0 < w i → Cara a l h (z i) (p i)) :
      Cara a l (h+1) (∑ i ∈ s, w i*z i) P

theorem precioCara {Z P a l : ℝ} {h : ℕ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hf : Cara a l h Z P) : Encierra Z P (l+h*(2*a)) := by
  induction hf with
  | @hoja j z p hz =>
    obtain ⟨h₁,h₂⟩ := encierraIff.mp hz
    exact encierraIff.mpr ⟨h₁,h₂.trans (le_add_of_nonneg_right (by positivity))⟩
  | @fila j ι s w z p p₀ hw he _ ih =>
    rw [Nat.cast_add,Nat.cast_one,show l+((j:ℝ)+1)*(2*a) = l+j*(2*a)+2*a by ring]
    exact filaBilateral s w z p hw ha' he ih

def pesoOrden (n J : ℕ) (α : ℝ) := (n:ℝ)^(-(α*((J:ℝ)+1)))
def precioPequeno (n J : ℕ) (lam cara : ℝ) :=
  pesoOrden n J lam + n * pesoOrden n J cara

theorem caraPequena {n J h : ℕ} {C lam cara Z P : ℝ}
    (hC : 0 ≤ C) (hn : h ≤ n) (ha : C * pesoOrden n J cara ≤ 1/2)
    (hf : Cara (C * pesoOrden n J cara) (C * pesoOrden n J lam) h Z P) :
    0 < Z ∧ |Real.log Z-P| ≤ 2*C * precioPequeno n J lam cara := by
  have hl : 0 ≤ pesoOrden n J lam := by unfold pesoOrden; positivity
  have hu : 0 ≤ pesoOrden n J cara := by unfold pesoOrden; positivity
  obtain ⟨hz,he⟩ := encierraIff.mp (precioCara (by positivity) ha hf)
  refine ⟨hz,he.trans ?_⟩
  unfold precioPequeno
  have h := mul_le_mul_of_nonneg_right (show (h:ℝ) ≤ n by exact_mod_cast hn)
    (show 0 ≤ 2*(C*pesoOrden n J cara) by positivity)
  linarith [mul_nonneg hC hl]

/-- Se descuenta sólo una potencia por la altura. El resto de los
costes es el de ReinasGanancia con el mismo orden auxiliar J. -/
theorem presupuestoComun {n J K : ℕ} {lam cara σ d C L : ℝ}
    (_hd : 0 < d) (hC : 0 ≤ C) (hL : 0 ≤ L) (hn : 0 < n) :
    L*(n:ℝ)^σ*(2*C*precioPequeno n J lam cara + C*(n:ℝ)^2*Real.exp (-d*(n:ℝ))) +
      C*(n:ℝ)^2/(n:ℝ)^(K+3) ≤ (2*L+1)*C * costeLlegada K J n lam cara σ d := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 0 ≤ precioPequeno n J lam cara := by unfold precioPequeno pesoOrden; positivity
  have eq : costeLlegada K J n lam cara σ d =
      (n:ℝ)^σ*precioPequeno n J lam cara +
      (n:ℝ)^σ*((n:ℝ)^2*Real.exp (-d*(n:ℝ))) + (n:ℝ)^2/(n:ℝ)^(K+3) := by
    unfold costeLlegada precioPequeno pesoOrden
    rw [Real.rpow_add hp, Real.rpow_neg hp.le ((K:ℝ)+3),
      show (K:ℝ)+3 = ((K+3:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast,
      show (n:ℝ)^(2:ℝ) = (n:ℝ)^2 by norm_num]
    ring
  rw [eq]
  have h₁ := mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hp.le σ) ht)
  have h₂ : 0 ≤ (L+1)*C*((n:ℝ)^σ*((n:ℝ)^2*Real.exp (-d*(n:ℝ)))) := by positivity
  have h₃ : 0 ≤ 2*L*C*((n:ℝ)^2/(n:ℝ)^(K+3)) := by positivity
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₁,h₂,h₃]

end
end ReinasInserta

namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

def tasa (p : ℕ) : ℝ := ((2:ℝ)^p)⁻¹
theorem tasa_pos (p : ℕ) : 0 < tasa p := by unfold tasa; positivity
def caja (B : ℝ) := B + (3*B*Real.exp 2 + 1)*B
theorem caja_pos {B : ℝ} (h : 0 ≤ B) : 0 ≤ caja B := by unfold caja; positivity

/-- El dato de interpolación fija el valor de cada hijo en el extremo.
Sólo la suma firmada tiene que extenderse por los discos. -/
def DatosFila {ι : Type} (n J p : ℕ) (B : ℝ) (s : Finset ι) (V : ι → ℝ) : Prop :=
  ∃ (H : ι → ℂ → ℂ) (r δ : ℝ) (N : ℕ), DatosDisco s H r B δ N ∧ δ ≤ 1 ∧
    (1/2:ℝ)^(N+1) ≤ δ ∧ δ ≤ B/(n:ℝ)^(J+1) ∧
    Tubo (fun z => (∑ i ∈ s, H i z)-1) r (caja B) p ∧
    ∀ i ∈ s, H i 1 = (V i : ℂ)

theorem continua {ι : Type} {n J p : ℕ} {B : ℝ} {s : Finset ι} {V : ι → ℝ}
    (hn : 0 < n) (hB : 0 ≤ B) (h : DatosFila n J p B s V) :
    |(∑ i ∈ s, V i)-1| ≤ caja B * pesoOrden n J (tasa p) := by
  obtain ⟨H,r,δ,N,hD,hδ,hN,hJ,ht,hV⟩ := h
  have hi := porDiscos ht (caja_pos hB) hn ((J:ℝ)+1) (by
    intro z hz
    refine (discoCorto hD hB hδ hN (by simpa using hz : ‖z‖ ≤ r)).trans ?_
    rw [Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)),
        show (J:ℝ)+1 = ((J+1:ℕ):ℝ) by simp, Real.rpow_natCast, ← div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 3*B*Real.exp 2+1)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hB) (by positivity))
  have hx : (∑ i ∈ s, H i 1) - 1 = (((∑ i ∈ s, V i) - 1 : ℝ) : ℂ) := by
    push_cast
    rw [sum_congr rfl hV]
  rw [hx, Complex.norm_real, Real.norm_eq_abs] at hi
  simpa only [pesoOrden,tasa,div_eq_mul_inv,mul_comm ((J:ℝ)+1)] using hi

inductive CaraInserta (n J p : ℕ) (B l : ℝ) : ℕ → ℝ → ℝ → Prop where
  | hoja {h : ℕ} {Z P : ℝ} (hZ : Encierra Z P l) : CaraInserta n J p B l h Z P
  | fila {h : ℕ} {ι : Type} (s : Finset ι) (w z v : ι → ℝ) (P : ℝ)
      (hw : ∀ i ∈ s, 0 ≤ w i)
      (hf : DatosFila n J p B s (fun i => w i * Real.exp (v i-P)))
      (hijos : ∀ i ∈ s, 0 < w i → CaraInserta n J p B l h (z i) (v i)) :
      CaraInserta n J p B l (h+1) (∑ i ∈ s, w i*z i) P

theorem aCara {n J p h : ℕ} {B l Z P : ℝ} (hn : 0 < n) (hB : 0 ≤ B)
    (hc : CaraInserta n J p B l h Z P) :
    Cara (caja B * pesoOrden n J (tasa p)) l h Z P := by
  induction hc with
  | hoja hz => exact .hoja hz
  | fila s w z v v₀ hw hf _ ih => exact .fila s w z v v₀ hw (continua hn hB hf) ih

end
end ReinasInserta

namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- p se fija con el corte antes de elegir el orden auxiliar. -/
def Exterior : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ p : ℕ, ∀ J : ℕ, 3 ≤ J →
    ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
        (procesoFisico Λlazos m J n).desvio π t z < ρ →
        ∃ (ι : Type) (s : Finset ι) (V : ι → ℝ), DatosFila n J p B s V ∧
          (∑ i ∈ s, V i) = ReinasTasas.fila J m b ρ π t h z

theorem exteriorDeDatos (ho : Exterior) : FilaCuarta 3 := by
  intro b hb hb1
  obtain ⟨p,hp'⟩ := ho b hb hb1
  obtain ⟨J,hJ⟩ := escogeJ 3 0 one_pos one_pos (tasa_pos p)
  obtain ⟨A,r,hA,hr,h⟩ := cola hb hb1 hJ.1
  obtain ⟨r',hr',h'⟩ := hp' J hJ.1
  refine ⟨min r r',lt_min hr hr',fun ρ hρ hρ' => ?_⟩
  obtain ⟨a,ha⟩ := h ρ hρ (le_min_iff.mp hρ').1
  obtain ⟨a',ha'⟩ := h' ρ hρ (le_min_iff.mp hρ').2
  refine ⟨max a a',fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := ha m (by omega)
  obtain ⟨B,hB,N',hN'⟩ := ha' m (by omega)
  let C := caja B
  have hC : 0 ≤ C := caja_pos hB
  obtain ⟨L,hL⟩ := saltoPequeno hρ
  refine ⟨Real.exp (2*A) * (2*A) * (1+C) + C,by positivity,N+N'+L,?_⟩
  intro n hn hp π t ht htb z hz hs hd
  have hd' : totalTC (Dfis m n) π t z < ρ := hd
  have hh := hN n (by omega) hp π
  have hx : |fila J m b ρ π t ht z - 1| ≤ C/(n:ℝ)^4 := by
    obtain ⟨ι,s,V,hV,he⟩ := hN' n (by omega) hp π t ht htb z hz hs hd
    rw [← he]
    refine (continua hp hB hV).trans ?_
    have u := hJ.2.2.2.2
    norm_num at u
    unfold pesoOrden
    refine (mul_le_mul_of_nonneg_left (bajaPotencia n 4 hp ?_) hC).trans_eq (by ring)
    push_cast
    linarith only [u]
  have hy := hh t htb.le z hz (by linarith only [hd',hρ])
  have h1 : 1 ≤ (n:ℝ)^4 := one_le_pow₀ (by exact_mod_cast hp)
  let d := 2*A/(n:ℝ)^4
  unfold ReinasTasas.fila at hx ⊢
  refine (perturba _ _ _ (by positivity) (show 0 ≤ d by unfold d; positivity) hx ?_).trans ?_
  · intro k hk
    obtain ⟨hlegal,hdc⟩ := hija ht hz hd' (hL n (by omega) hp) hk
    have hv := hh (t+1) htb _ hlegal hdc
    rw [abs_sub_comm,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hv hy).trans_eq (by unfold d;ring))
  · have he := Real.exp_le_exp.mpr (show d ≤ 2*A from div_le_self (by positivity) h1)
    have hl := div_le_self hC h1
    calc
      _ ≤ Real.exp (2*A) * d * (1+C) + C/(n:ℝ)^4 := by
        unfold d at *
        gcongr
      _ = _ := by unfold d; ring

end
end ReinasInserta
