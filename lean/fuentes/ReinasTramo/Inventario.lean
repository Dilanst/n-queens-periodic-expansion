import ReinasTramo.Techo
import ReinasTramo.Mascara
namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000


/-- Datos finitos. No se piden pesos físicos, logaritmos, una desigualdad
de entropía ni una estimación del número de terminaciones. -/
structure Inventario (n : ℕ) (L : Finset ℕ) (M s : ℕ) (q : ℝ) where
  α : Type
  γ : Type
  T : Finset α
  R : α → Ind n L → Prop
  a : ℕ → α → Ind n L
  g : ℕ → α → γ
  d : α → ℕ → ℝ
  libre : ℕ → α → Ind n L → Prop
  nonempty : T.Nonempty
  tam : L.card = M + 3*s
  tarifa : ∃ v, ∀ e, ReinasMascara.lectura (inc n L) v e = 1
  cubre : ∀ x ∈ T, ∀ j, ((range M).filter fun i => j ∈ inc n L (a i x)).card = 1
  celdas : ∀ x ∈ T, (univ.filter (R x)).card ≤ s
  tipo : ∀ x ∈ T, ∀ e, R x e → (inc n L e).card = 4
  frecuencia : ∀ i < M,
    (∑ x ∈ T, if (inc n L (a i x)).card = 1 then (1:ℝ) else 0) = T.card * (((M:ℝ)-s)/M)
  final : ∀ x ∈ T, d x 0 = 1
  inicio : ∀ x ∈ T, d x M = q * (M.factorial:ℝ)
  antes : ∀ i < M, ∀ x ∈ T, d x (i+1) = ((T.filter (fun y => g i y = g i x)).card:ℝ)
  tras : ∀ i < M, ∀ x ∈ T, d x i =
    ((T.filter (fun y => g i y = g i x ∧ a i y = a i x)).card:ℝ)
  sigue : ∀ i < M, ∀ x ∈ T, ∀ y ∈ T, g i y = g i x → libre i x (a i y)
  cuenta : ∀ i < M, ∀ e,
    (∑ x ∈ T, if libre i x e then (1:ℝ) else 0) =
      ∑ x ∈ T, if (inc n L e).card = 1 ∨ R x e then ((i+1:ℕ):ℝ)/M
        else ((i+1:ℕ).descFactorial 4:ℝ) / M.descFactorial 4

variable {n M s : ℕ} {L : Finset ℕ} {q : ℝ} (o : Inventario n L M s q)

theorem leerCobertura (x : o.α) (hx : x ∈ o.T) (w : Fin L.card → ℝ) :
    ∑ i ∈ range M, ReinasMascara.lectura (inc n L) w (o.a i x) = ∑ j, w j := by
  have h (i : ℕ) : ReinasMascara.lectura (inc n L) w (o.a i x) =
      ∑ j, if j ∈ inc n L (o.a i x) then w j else 0 := by
    rw [← sum_filter]
    simp [ReinasMascara.lectura]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter,sum_const,o.cubre x hx j,one_smul]

theorem totalPoisson (O : Inventario n L M s q) {p : Ind n L → ℝ}
    (hp : EsPunto n L 0 p) : (∑ e, p e) = M := by
  obtain ⟨v,hv⟩ := O.tarifa
  obtain ⟨x,hx⟩ := O.nonempty
  have h := leerCobertura O x hx v
  have hc := parMargen (a:=inc n L) (I:=univ) (J:=univ) (fun _ _ => subset_univ _) p v
  have he (j) : ReinasMascara.margen (inc n L) univ p j = 1 := hp.eq j (mem_univ j)
  simp only [hv, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  simp only [hv, mul_one, he, one_mul] at hc
  exact hc.trans h.symm

theorem productoFisico (x : o.α) (hx : x ∈ o.T) {p : Ind n L → ℝ} (hp : EsPunto n L 0 p) :
    (∑ i ∈ range M, Real.log (p (o.a i x))) = -ReinasTrayecto.valor n L - 3*(s:ℝ) := by
  obtain ⟨w,hw⟩ := hp.estacion
  have he (e) : p e = Real.exp (ReinasMascara.lectura (inc n L) w e) := by simpa using hw e
  have ha := accionAnterior he hp.eq
  have hu : ReinasTrayecto.valor n L = accionPadre p w := by
    unfold ReinasTrayecto.valor elegida
    rw [dif_pos (show ∃ t, esAccion (inc n L) univ univ t from ⟨_,ha⟩)]
    exact unicaAccion (fun i _ => subset_univ _) (Exists.choose_spec _) ha
  have hh (i) := congrArg Real.log (he (o.a i x))
  simp only [Real.log_exp] at hh
  simp_rw [hh]
  rw [leerCobertura o x hx,hu,accionPadre,totalPoisson o hp]
  linarith only [show (L.card:ℝ) = (M:ℝ) + 3*s by exact_mod_cast o.tam]

theorem construye (O : Inventario n L M s q) {p : Ind n L → ℝ} {D : ℝ}
    (hp : EsPunto n L 0 p) (hs : 0 < s) (hd : 0 ≤ D)
    (hb : ∀ e, (inc n L e).card = 4 → p e ≤ D/s) :
    Nonempty (Ordenes M s q (ReinasTrayecto.valor n L) D) := by
  refine ⟨{
    α := O.α, β := Ind n L, γ := O.γ, T := O.T, E := univ, p := p
    S := fun e => (inc n L e).card = 1, R := O.R, a := O.a, g := O.g, d := O.d, libre := O.libre
    P := fun i x e => if (inc n L e).card = 1 ∨ O.R x e then ((i+1:ℕ):ℝ)/M
        else ((i+1:ℕ).descFactorial 4:ℝ) / M.descFactorial 4
    nonempty := O.nonempty, pos := fun e _ => hp.pos e, total := totalPoisson O hp
    nuevo := fun _ _ _ _ => mem_univ _, peso := fun x hx => productoFisico O x hx hp
    diagonal := ?_, frecuencia := fun i hi => by
      refine Eq.trans ?_ (O.frecuencia i hi)
      apply sum_congr rfl
      intro x _
      by_cases h : (inc n L (O.a i x)).card = 1 <;> simp [h]
    final := O.final, inicio := O.inicio
    antes := O.antes, tras := fun i hi x hx => by
      refine (O.tras i hi x hx).trans ?_
      apply congrArg (fun v : ℕ => (v:ℝ))
      apply congrArg Finset.card
      ext y
      simp only [mem_filter]
    sigue := O.sigue, cuenta := fun i hi e _ => O.cuenta i hi e
    simple := fun i hi x hx e _ h => by simp [h]
    cuatro := fun i hi x hx e _ h h' => by simp [h,h'] }⟩
  intro x hx
  rw [← sum_filter]
  refine (sum_le_sum (g:=fun _ => D/s) (fun e he => hb e (O.tipo x hx e (mem_filter.mp he).2))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (O.celdas x hx)) (by positivity : 0 ≤ D/s)).trans_eq
    (by field_simp)

/-- La parte que debe proporcionar la permutación uniforme de cada cubierta. -/
def LibroFinito : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (π : OrdenFila n) (t : ℕ), t < n →
    ∀ z, ParcialLegal π t z → 0 < terminan (filasRuta π t) z →
      ∃ M, 0 < M ∧ n-t ≤ M ∧ M ≤ 6*n ∧
        Nonempty (Inventario n (vivas π t z) M (n-t) (terminan (filasRuta π t) z))

theorem codigoFisico (h : LibroFinito) : Codificacion := by
  intro C c γ b hC hc hg hg1 hb _
  obtain ⟨N,hN⟩ := poissonMascara hC hc hg hg1 hb
  refine ⟨2*C, by positivity,N,?_⟩
  intro n hn hp π t ht hb' z hz p hP hq
  obtain ⟨M,hm,hs,hu,⟨O⟩⟩ := h n hp π t ht z hz hq
  obtain ⟨he,hb''⟩ := hN n hn hp π t ht hb' z hz p hP
  exact ⟨M,hm,hs,hu,construye O he (by omega) (by positivity : 0 ≤ 2*C) hb''⟩

theorem salidaPorLibro (h : LibroFinito) : LeySalidaFis Λlazos := b7 (codigoFisico h)

end
end ReinasTramo
