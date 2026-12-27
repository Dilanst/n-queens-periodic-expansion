import ReinasComponentes.Trazas

namespace ReinasComponentes
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
variable {n : ℕ}
abbrev PuntoV (n : ℕ) := Fin n × Fin n

/-- Separación de los tres dominios de integración del término amplificado.
La suma de contactos se normaliza en dimensión tres. El sumando diagonal
p = q conserva sus cuatro contribuciones en esa misma suma. -/
def soportePuntoV (p : Fin n × Fin n) := inc n (raiz n) (atomoCeldaV p)

def comunesV (p q : Fin n × Fin n) := ((soportePuntoV p ∩ soportePuntoV q).card:ℝ)

theorem cupoPorLineaV (i : LineasD n) :
    (univ.filter (fun p : Fin n × Fin n => i ∈ soportePuntoV p)).card ≤ n := by
  let S := univ.filter (fun p : Fin n × Fin n => i ∈ soportePuntoV p)
  let k := enumera (raiz n) i
  have hs (p : Fin n × Fin n) (h : p ∈ S) :
      k = p.1.val ∨ k = n + p.2.val ∨ k = 2*n + (n + p.1.val - p.2.val) ∨
        k = 4*n + (p.1.val + p.2.val + 1) := by
    have hh := (mem_filter.mp h).2
    rw [soportePuntoV,reduce_mem,soporteCeldaV] at hh
    simpa only [cuatro,idD,idA,mem_insert,mem_singleton] using hh
  let f := fun p : Fin n × Fin n => if k < n then p.2 else p.1
  have hi : Set.InjOn f S := by
    intro p hp q hq h
    have hx := hs p hp
    have hy := hs q hq
    unfold f at h
    split at h
    · have he := congrArg Fin.val h
      exact Prod.ext (Fin.ext (by omega)) h
    · have he := congrArg Fin.val h
      exact Prod.ext h (Fin.ext (by omega))
  change S.card ≤ _
  rw [← card_image_of_injOn hi]
  simpa only [card_univ,Fintype.card_fin] using card_le_univ (S.image f)

theorem cupoPorCeldaV (p : Fin n × Fin n) :
    (∑ q : Fin n × Fin n, comunesV p q) ≤ 4*(n:ℝ) := by
  have hc : (soportePuntoV p).card = 4 :=
    (soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV p⟩
  calc
    _ = ∑ q : Fin n × Fin n, ∑ i ∈ soportePuntoV p,
        if i ∈ soportePuntoV q then (1:ℝ) else 0 := by
      simp [comunesV,← sum_filter,filter_mem_eq_inter]
    _ ≤ ∑ _i ∈ soportePuntoV p, (n:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast cupoPorLineaV i
    _ = _ := by simp [hc]

theorem masaContactosV (n : ℕ) :
    (∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, comunesV p q) ≤ 4*(n:ℝ)^3 := by
  refine (sum_le_sum (fun p _ => cupoPorCeldaV p)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin]
  push_cast
  ring

def entradaEscaladaV (X : MatV n) (p q : Fin n × Fin n) :=
  (n:ℝ)*enlaceV X (atomoCeldaV p) (atomoCeldaV q)

def diagonalEscaladaV (X : MatV n) (p : Fin n × Fin n) :=
  (n:ℝ)*diagonalLeidaV X (atomoCeldaV p)

def piezaDosV (r₀ : Fin n → Fin n → ℝ) (X : MatV n) (p : Fin n × Fin n) :=
  let r := r₀ p.1 p.2
  27*(r^2*r) + (3*entradaEscaladaV X p p - 3/2*diagonalEscaladaV X p)*r^2

def factorParV (r₀ : Fin n → Fin n → ℝ) (X : MatV n) (p : Fin n × Fin n) (u : ℝ) :=
  let r := r₀ p.1 p.2
  u*r^2 + (entradaEscaladaV X p p - diagonalEscaladaV X p)*r*(1/2)

def piezaTresV (r₀ : Fin n → Fin n → ℝ) (X : MatV n) (p q : Fin n × Fin n) :=
  factorParV r₀ X p (21/4) * (3*(r₀ q.1 q.2)^2)

def piezaCuatroV (r₀ : Fin n → Fin n → ℝ) (X : MatV n) (p q : Fin n × Fin n) :=
  entradaEscaladaV X p q * factorParV r₀ X p (9/2) * (3*(r₀ q.1 q.2)^2)

theorem tresPiezasV (hn : 0 < n) (X : MatV n) (p : Fin n × Fin n) :
    muestraCuboV X p = piezaDosV (tablaRaiz n) X p -
      (∑ q, comunesV p q * piezaTresV (tablaRaiz n) X p q)/(n:ℝ) -
      (∑ q, piezaCuatroV (tablaRaiz n) X p q)/(n:ℝ)^2 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h₁ : (∑ q, comunesV p q * piezaTresV (tablaRaiz n) X p q)/(n:ℝ) =
      factorParV (tablaRaiz n) X p (21/4)*cargaCuboV 1 p := by
    rw [cargaContactosV,← mul_div_assoc,mul_sum]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    unfold piezaTresV comunesV soportePuntoV
    exact mul_left_comm _ _ _
  have h₂ : (∑ q, piezaCuatroV (tablaRaiz n) X p q)/(n:ℝ)^2 =
      factorParV (tablaRaiz n) X p (9/2)*cargaCuboV X p := by
    rw [cargaCuboV,← mul_div_assoc,mul_sum,sum_div,sum_div]
    refine sum_congr rfl fun q _ => ?_
    unfold piezaCuatroV entradaEscaladaV
    field_simp
    ring
  rw [h₁,h₂]
  dsimp only [muestraCuboV,polinomioCuboV,celdaUnoV,piezaDosV,factorParV,
    entradaEscaladaV,diagonalEscaladaV]
  ring

def mediaDosV (r₀ : Fin n → Fin n → ℝ) (X : MatV n) := (∑ p, piezaDosV r₀ X p)/(n:ℝ)^2

def mediaTresV (r₀ : Fin n → Fin n → ℝ) (X : MatV n) := (∑ p, ∑ q, comunesV p q * piezaTresV r₀ X p q)/(n:ℝ)^3

def mediaCuatroV (r₀ : Fin n → Fin n → ℝ) (X : MatV n) := (∑ p, ∑ q, piezaCuatroV r₀ X p q)/(n:ℝ)^4

theorem tresDimensionesV (hn : 0 < n) (X : MatV n) :
    casillasFisicasV X = mediaDosV (tablaRaiz n) X - mediaTresV (tablaRaiz n) X - mediaCuatroV (tablaRaiz n) X := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [casillasFisicasV,tresPiezasV hn,sum_sub_distrib,← sum_div,
    mediaDosV,mediaTresV,mediaCuatroV]
  field_simp
  ring

theorem precioContactosV (hn : 0 < n) {F G : (Fin n × Fin n) → (Fin n × Fin n) → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ p q, |F p q - G p q| ≤ δ) :
    |(∑ p, ∑ q, comunesV p q * F p q)/(n:ℝ)^3 -
      (∑ p, ∑ q, comunesV p q * G p q)/(n:ℝ)^3| ≤ 4*δ := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [← sub_div,abs_div,abs_of_pos (show 0 < (n:ℝ)^3 by positivity),div_le_iff₀ (by positivity)]
  simp only [← sum_sub_distrib,← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p : PuntoV n, ∑ q : PuntoV n, comunesV p q * δ := by
      refine sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
      have hp : 0 ≤ comunesV p q := by unfold comunesV; positivity
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (h p q) hp
    _ ≤ _ := by
      simp only [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (masaContactosV n) hδ).trans_eq (by ring)

def ParalelasV (f g : ∀ n, PuntoV n → PuntoV n → ℝ) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ p q,
    |f n p q| ≤ A ∧ |f n p q - g n p q| ≤ B/(n:ℝ)^2

section Algebra
variable {f g u v : ∀ n, PuntoV n → PuntoV n → ℝ}

theorem fijaPV (c : ℝ) : ParalelasV (fun _ _ _ => c) (fun _ _ _ => c) :=
  ⟨|c|,0,abs_nonneg _,le_rfl,Eventually.of_forall fun _ _ _ => ⟨le_rfl,by simp⟩⟩

theorem sumaPV (hf : ParalelasV f g) (hu : ParalelasV u v) :
    ParalelasV (fun n p q => f n p q + u n p q) (fun n p q => g n p q + v n p q) := by
  obtain ⟨A,B,ha,hb,h⟩ := hf
  obtain ⟨C,D,hc,hd,k⟩ := hu
  refine ⟨A+C,B+D,by positivity,by positivity,?_⟩
  filter_upwards [h,k] with n hn kn
  intro p q
  refine ⟨(abs_add_le _ _).trans (add_le_add (hn p q).1 (kn p q).1),?_⟩
  rw [add_sub_add_comm,add_div]
  exact (abs_add_le _ _).trans (add_le_add (hn p q).2 (kn p q).2)

theorem restaPV (hf : ParalelasV f g) (hu : ParalelasV u v) :
    ParalelasV (fun n p q => f n p q - u n p q) (fun n p q => g n p q - v n p q) := by
  obtain ⟨A,B,ha,hb,h⟩ := hf
  obtain ⟨C,D,hc,hd,k⟩ := hu
  refine ⟨A+C,B+D,by positivity,by positivity,?_⟩
  filter_upwards [h,k] with n hn kn
  intro p q
  refine ⟨(abs_sub _ _).trans (add_le_add (hn p q).1 (kn p q).1),?_⟩
  rw [show f n p q - u n p q - (g n p q - v n p q) =
    (f n p q - g n p q) - (u n p q - v n p q) by abel,add_div]
  exact (abs_sub _ _).trans (add_le_add (hn p q).2 (kn p q).2)

theorem productoPV (hf : ParalelasV f g) (hu : ParalelasV u v) :
    ParalelasV (fun n p q => f n p q * u n p q) (fun n p q => g n p q * v n p q) := by
  obtain ⟨A,B,ha,hb,h⟩ := hf
  obtain ⟨C,D,hc,hd,k⟩ := hu
  refine ⟨A*C,B*C+(A+B)*D,by positivity,by positivity,?_⟩
  filter_upwards [h,k,eventually_ge_atTop 1] with n hn kn h₀
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast h₀
  intro p q
  obtain ⟨hx,hy⟩ := hn p q
  obtain ⟨hz,hw⟩ := kn p q
  have hg : |g n p q| ≤ A+B := by
    have h' := abs_sub (f n p q) (f n p q - g n p q)
    rw [sub_sub_cancel] at h'
    exact h'.trans (add_le_add hx (hy.trans (div_le_self hb (one_le_pow₀ hn'))))
  rw [abs_mul]
  refine ⟨mul_le_mul hx hz (abs_nonneg _) ha,?_⟩
  rw [show f n p q*u n p q - g n p q*v n p q =
      (f n p q - g n p q)*u n p q + g n p q*(u n p q - v n p q) by ring,
    show (B*C+(A+B)*D)/(n:ℝ)^2 = B/(n:ℝ)^2*C + (A+B)*(D/(n:ℝ)^2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hy hz (abs_nonneg _) (by positivity))
    (mul_le_mul hg hw (abs_nonneg _) (by positivity))

theorem cuadradoPV (hf : ParalelasV f g) :
    ParalelasV (fun n p q => (f n p q)^2) (fun n p q => (g n p q)^2) := by
  simpa only [pow_two] using productoPV hf hf

theorem cambiaIndicesPV (hf : ParalelasV f g) (i j : ∀ n, PuntoV n → PuntoV n → PuntoV n) :
    ParalelasV (fun n p q => f n (i n p q) (j n p q)) (fun n p q => g n (i n p q) (j n p q)) := by
  obtain ⟨A,B,ha,hb,h⟩ := hf
  refine ⟨A,B,ha,hb,?_⟩
  filter_upwards [h] with n hn
  exact fun p q => hn _ _

end Algebra

def CercanasV (r s : ∀ n, Fin n → Fin n → ℝ) (X Y : ∀ n, MatV n) :=
  ParalelasV (fun n p _ => r n p.1 p.2) (fun n p _ => s n p.1 p.2) ∧
  ParalelasV (fun n p _ => diagonalEscaladaV (X n) p)
    (fun n p _ => diagonalEscaladaV (Y n) p) ∧
  ParalelasV (fun n => entradaEscaladaV (X n)) (fun n => entradaEscaladaV (Y n))

theorem polinomiosPV {r s : ∀ n, Fin n → Fin n → ℝ} {X Y : ∀ n, MatV n}
    (h : CercanasV r s X Y) :
    ParalelasV (fun n p _ => piezaDosV (r n) (X n) p) (fun n p _ => piezaDosV (s n) (Y n) p) ∧
    ParalelasV (fun n => piezaTresV (r n) (X n)) (fun n => piezaTresV (s n) (Y n)) ∧
    ParalelasV (fun n => piezaCuatroV (r n) (X n)) (fun n => piezaCuatroV (s n) (Y n)) := by
  obtain ⟨hr,hd,he⟩ := h
  have hr₂ := cuadradoPV hr
  have hu := cambiaIndicesPV he (fun _ p _ => p) (fun _ p _ => p)
  have hv := cambiaIndicesPV hr₂ (fun _ _ q => q) (fun _ _ q => q)
  have hf (a : ℝ) :
      ParalelasV (fun n p _ => factorParV (r n) (X n) p a)
        (fun n p _ => factorParV (s n) (Y n) p a) :=
    sumaPV (productoPV (fijaPV a) hr₂)
      (productoPV (productoPV (restaPV hu hd) hr) (fijaPV (1/2)))
  exact ⟨sumaPV (productoPV (fijaPV 27) (productoPV hr₂ hr))
    (productoPV (restaPV (productoPV (fijaPV 3) hu) (productoPV (fijaPV (3/2)) hd)) hr₂),
    productoPV (hf (21/4)) (productoPV (fijaPV 3) hv),
    productoPV (productoPV he (hf (9/2))) (productoPV (fijaPV 3) hv)⟩

def tresMediasV (r : Fin n → Fin n → ℝ) (X : MatV n) :=
  mediaDosV r X - mediaTresV r X - mediaCuatroV r X

theorem precioMediasV {r s : ∀ n, Fin n → Fin n → ℝ} {X Y : ∀ n, MatV n}
    (h : CercanasV r s X Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      |tresMediasV (r n) (X n) - tresMediasV (s n) (Y n)| ≤ K/(n:ℝ)^2 := by
  obtain ⟨⟨_,A,_,ha,h₁⟩,⟨_,B,_,hb,h₂⟩,⟨_,C,_,hc,h₃⟩⟩ := polinomiosPV h
  refine ⟨A+4*B+C,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,eventually_ge_atTop 1] with n h₁ h₂ h₃ hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : |mediaDosV (r n) (X n) - mediaDosV (s n) (Y n)| ≤ A/(n:ℝ)^2 := by
    rw [mediaDosV,mediaDosV,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2),
      ← sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => (h₁ p p).2).trans_eq ?_)
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [← pow_two,mul_comm ((n:ℝ)^2),div_mul_cancel₀ _ (by positivity)]
  have hk : |mediaTresV (r n) (X n) - mediaTresV (s n) (Y n)| ≤ 4*B/(n:ℝ)^2 := by
    rw [mul_div_assoc]
    exact precioContactosV (by omega) (by positivity) (fun p q => (h₂ p q).2)
  have hj : |mediaCuatroV (r n) (X n) - mediaCuatroV (s n) (Y n)| ≤ C/(n:ℝ)^2 := by
    rw [mediaCuatroV,mediaCuatroV,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^4),
      div_le_iff₀ (by positivity)]
    simp only [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => (h₃ p q).2)).trans_eq ?_)
    simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    field_simp
    ring
  have hd (a b c d : ℝ) : a-b-(c-d) = a-c-(b-d) := by ring
  rw [tresMediasV,tresMediasV,hd,hd (mediaDosV _ _),add_div,add_div]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hm hk)) hj)

/-- En esta aproximación también las entradas de G dentro de los
productos de longitudes uno a tres usan el perfil continuo muestreado. -/
def cortaPerfilV (P : ReinasTaylor.Perfil) (J : Linea → Linea → ℝ) (n : ℕ) : MatV n :=
  if hn : 0 < n then
    let h := 1/(n:ℝ)
    let G := mallaPesos hn (ReinasEnergia.peso P)
    let B := muestraInv (lineaFis (hn:=hn)) J
    (h • (ReinasOperador.regular h G B 1)).submatrix (lineasHojas hn) (lineasHojas hn)
  else 0

theorem precioPerfilV (hn : 128 ≤ n) (P : ReinasTaylor.Perfil) (J : Linea → Linea → ℝ)
    {T C a : ℝ}
    (hc : Conclusion (muestraInv (lineaFis (hn:=(by omega : 0 < n))) J)
      (mallaPesos (by omega : 0 < n) (tablaRaiz n))
      (mallaPesos (by omega : 0 < n) (ReinasEnergia.peso P)) (1/n) T C a a 1) :
    Entradas (restoGram n - cortaPerfilV P J n) (costeCampo T C a a 1 * (1/(n:ℝ))^3) := by
  have hp : 0 < n := by omega
  let h := 1/(n:ℝ)
  have hh : 0 < h := by unfold h; positivity
  let G := mallaPesos hp (ReinasEnergia.peso P)
  let B := muestraInv (lineaFis (hn:=hp)) J
  obtain ⟨X,hx,_,_,hprecio⟩ := hc
  have hinv : (gramCero n)⁻¹ = X.submatrix (lineasHojas hp) (lineasHojas hp) := by
    rw [gramRaizFisica hn,Matrix.inv_submatrix_equiv,Matrix.inv_eq_left_inv hx]
  intro i j
  let u := lineasHojas hp i
  let v := lineasHojas hp j
  let y := ReinasOperador.regular h G B 1 u v
  let e := (1:Matrix (Etiqueta n hp) (Etiqueta n hp) ℝ) u v
  have hi : |(e - X u v)/h + y| ≤ costeCampo T C a a 1 * h^2 := by
    simpa only [pasoInv,smul_zero,add_zero,ReinasOperador.campo,Matrix.sub_apply,
      Matrix.zero_apply,zero_sub,sub_neg_eq_add] using hprecio 0 u v
  have hid : (1 : MatV n) i j = e := by simp [e,u,v,Matrix.one_apply]
  rw [Matrix.sub_apply,restoGram,Matrix.sub_apply,hinv,Matrix.submatrix_apply,hid,
    cortaPerfilV,dif_pos hp,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul]
  change |X u v - e - h*y| ≤ costeCampo T C a a 1 * h^3
  rw [show X u v - e - h*y = -(((e-X u v)/h+y)*h) by field_simp;ring,
    abs_neg,abs_mul,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_right hi hh.le).trans_eq (by rw [pow_succ h 2,mul_assoc])

theorem nucleoMuestreadoV :
    ∃ (P : ReinasTaylor.Perfil) (N : Nucleo Linea ReinasL2.Espacio) (a D : ℝ),
      nucleoFisicoJ P N ∧ 0 ≤ a ∧ 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      (∀ i j, |tablaRaiz n i j - ReinasEnergia.peso P i j| ≤ a/(n:ℝ)^2) ∧
      Entradas (restoGram n - cortaPerfilV P N.J n) (D*(1/(n:ℝ))^3) := by
  obtain ⟨P,X,a,hp,_,ha,hX⟩ := casoFisico
  obtain ⟨δ,_,_,N,M,hH,hc,hq,hK,_,hinv⟩ := inversaCasillas hp
  let T := costeHilbert δ M (3*M)
  let C := costeHJ M T
  obtain ⟨n₀,h0⟩ := hinv a a ha ha
  refine ⟨P,N,a,|costeCampo T C a a 1|,⟨hp,hH,hc,hq,hK⟩,ha,abs_nonneg _,?_⟩
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 128] with n hk hm
  have hn : 0 < n := by omega
  have hr : ∀ i j, |tablaRaiz n i j - ReinasEnergia.peso P i j| ≤ a/(n:ℝ)^2 := by
    obtain ⟨he,_,_,hij⟩ := hX n hm
    intro i j
    rw [tablaDeExacta hn _ he]
    exact hij i j
  have hr' : ∀ i j, |tablaRaiz n i j - ReinasEnergia.peso P i j| ≤ a*(1/(n:ℝ))^2 := by
    simpa only [div_pow,one_pow,mul_one_div] using hr
  have h := h0 n hk hn (tablaRaiz n) (ReinasEnergia.peso P) 1 hr' hr' (by intro h; omega)
  refine ⟨hr,fun i j => ?_⟩
  exact (precioPerfilV hm P N.J h i j).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))

theorem escalaEnlacesV {X : MatV n} {B : ℝ} (h : Entradas X B) (p q : PuntoV n) :
    |diagonalEscaladaV X p| ≤ (n:ℝ)*(4*B) ∧
    |entradaEscaladaV X p q| ≤ (n:ℝ)*(4*(4*B)) := by
  have hc (z : PuntoV n) : (inc n (raiz n) (atomoCeldaV z)).card = 4 :=
    (soporte n (raiz n) _).2.2.mpr ⟨_,_,soporteCeldaV z⟩
  have hs (z : PuntoV n) (f : LineasD n → ℝ) (a : ℝ) (ha : ∀ i, |f i| ≤ a) :
      |∑ i ∈ inc n (raiz n) (atomoCeldaV z), f i| ≤ 4*a := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ha i).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,hc]
    norm_num
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  simp only [diagonalEscaladaV,entradaEscaladaV,abs_mul,abs_of_nonneg hn]
  exact ⟨mul_le_mul_of_nonneg_left (hs p (fun i => X i i) B fun i => h i i) hn,
    mul_le_mul_of_nonneg_left (hs p (fun i => ∑ j ∈ inc n (raiz n) (atomoCeldaV q), X i j) (4*B)
      fun i => hs q (X i) B (h i)) hn⟩

theorem cercaniaNucleosV {X Y : ∀ n, MatV n} {T D : ℝ} (ht : 0 ≤ T) (hd : 0 ≤ D)
    (h : ∀ᶠ n : ℕ in atTop, Entradas (X n) (T/(n:ℝ)) ∧
      Entradas (X n - Y n) (D*(1/(n:ℝ))^3)) :
    ParalelasV (fun n p _ => diagonalEscaladaV (X n) p)
      (fun n p _ => diagonalEscaladaV (Y n) p) ∧
    ParalelasV (fun n => entradaEscaladaV (X n)) (fun n => entradaEscaladaV (Y n)) := by
  constructor
  · refine ⟨4*T,4*D,by positivity,by positivity,?_⟩
    filter_upwards [h,eventually_ge_atTop 1] with n hn h₀
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    intro p q
    have he : diagonalEscaladaV (X n) p - diagonalEscaladaV (Y n) p =
        diagonalEscaladaV (X n - Y n) p := by
      simp only [diagonalEscaladaV,diagonalLeidaV,Matrix.sub_apply,sum_sub_distrib,mul_sub]
    rw [he]
    exact ⟨(escalaEnlacesV hn.1 p q).1.trans_eq (by
        rw [mul_left_comm (n:ℝ) 4,mul_comm (n:ℝ),div_mul_cancel₀ _ hn'.ne']),
      (escalaEnlacesV hn.2 p q).1.trans_eq (by field_simp; ring)⟩
  · refine ⟨16*T,16*D,by positivity,by positivity,?_⟩
    filter_upwards [h,eventually_ge_atTop 1] with n hn h₀
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    intro p q
    have he : entradaEscaladaV (X n) p q - entradaEscaladaV (Y n) p q =
        entradaEscaladaV (X n - Y n) p q := by
      simp only [entradaEscaladaV,enlaceV,Matrix.sub_apply,sum_sub_distrib,mul_sub]
    rw [he]
    exact ⟨(escalaEnlacesV hn.1 p q).2.trans_eq (by field_simp; ring),
      (escalaEnlacesV hn.2 p q).2.trans_eq (by field_simp; ring)⟩

theorem comparaMuestreoV :
    ∃ (P : ReinasTaylor.Perfil) (N : Nucleo Linea ReinasL2.Espacio),
      nucleoFisicoJ P N ∧ CercanasV tablaRaiz (fun _ => ReinasEnergia.peso P)
        (corta nucleoV.J 1) (cortaPerfilV P N.J) := by
  obtain ⟨P,N,a,D,hN,ha,hd,h⟩ := nucleoMuestreadoV
  obtain ⟨B,hb,hB⟩ := controlNucleoV.2
  obtain ⟨T,ht,hT⟩ := entradasInversaFisica
  refine ⟨P,N,hN,?_,?_⟩
  · obtain ⟨_,M,_,_,_,k,hm⟩ := cotasPoisson
    refine ⟨|M|,a,abs_nonneg _,ha,?_⟩
    filter_upwards [h,eventually_ge_atTop k,eventually_ge_atTop 128] with n hn hk hn'
    intro p q
    refine ⟨?_,hn.1 _ _⟩
    have hpos : 0 ≤ tablaRaiz n p.1 p.2 := by
      rw [← tablaCeldaV p]
      exact mul_nonneg (by positivity) ((perfilOrigen hn').pos _).le
    rw [abs_of_nonneg hpos]
    exact ((hm n hk (by omega)).2.1 p.1 p.2).2.trans (le_abs_self _)
  · apply cercaniaNucleosV (T:=T+B) (D:=B+D) (by positivity) (by positivity)
    filter_upwards [h,hB,hT,eventually_ge_atTop 1] with n hn he ht' h₀
    refine ⟨cotaCorta (by omega) hb ht' he,fun i j => ?_⟩
    have h' := abs_sub ((restoGram n - cortaPerfilV P N.J n) i j)
      ((restoGram n - corta nucleoV.J 1 n) i j)
    rw [Matrix.sub_apply,Matrix.sub_apply,sub_sub_sub_cancel_left] at h'
    rw [Matrix.sub_apply,add_mul,add_comm]
    exact h'.trans (add_le_add (hn.2 i j) (he i j))

/-- Se sustituye el perfil en todas las apariciones del término amplificado,
incluida la malla dentro del núcleo, con coste total O(1/n) tras amplificar. -/
theorem muestreoFisicoV :
    ∃ (P : ReinasTaylor.Perfil) (N : Nucleo Linea ReinasL2.Espacio) (K : ℝ),
      nucleoFisicoJ P N ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      |casillasFisicasV (corta nucleoV.J 1 n) -
        tresMediasV (ReinasEnergia.peso P) (cortaPerfilV P N.J n)| ≤ K/(n:ℝ)^2 := by
  obtain ⟨P,N,hN,h⟩ := comparaMuestreoV
  obtain ⟨K,hk,hK⟩ := precioMediasV h
  refine ⟨P,N,K,hN,hk,?_⟩
  filter_upwards [hK,eventually_ge_atTop 1] with n hn h₀
  rw [tresDimensionesV (show 0 < n by omega)]
  exact hn

def mallaPerfilV (P : ReinasTaylor.Perfil) (J : Linea → Linea → ℝ) (n : ℕ) :=
  (n:ℝ)*tresMediasV (ReinasEnergia.peso P) (cortaPerfilV P J n) +
    cuboSegundoV (corta nucleoV.J 1 n)

theorem limitePerfilMuestreadoV :
    ∃ (P : ReinasTaylor.Perfil) (N : Nucleo Linea ReinasL2.Espacio),
      nucleoFisicoJ P N ∧
      Tendsto (fun n => mallaV nucleoV.J n - mallaPerfilV P N.J n) atTop (𝓝 0) := by
  obtain ⟨P,N,K,hN,_,h⟩ := muestreoFisicoV
  refine ⟨P,N,hN,?_⟩
  have h0 : Tendsto (fun n : ℕ => K/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => (n:ℝ) * (casillasFisicasV (corta nucleoV.J 1 n) -
      tresMediasV (ReinasEnergia.peso P) (cortaPerfilV P N.J n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [h,eventually_ge_atTop 1] with n hn h₀
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hn']
    refine (mul_le_mul_of_nonneg_left hn hn'.le).trans_eq ?_
    field_simp
    ring
  have ht := limiteCasillasFisicasV.add hm
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  unfold mallaPerfilV
  ring

end
end ReinasComponentes
