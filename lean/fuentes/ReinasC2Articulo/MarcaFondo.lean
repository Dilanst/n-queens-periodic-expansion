import ReinasC2Conjunto

/-! Artículo 6, lema del fondo. Sólo la componente conexa con marca
de los costes uno y dos sobre el fondo uniforme de lado uno. -/
namespace ReinasC2Articulo.MarcaFondo
open Finset ReinasCoste ReinasConjunto ReinasCorrespondencia ReinasExtraccion
open ReinasMetas.Puertos ReinasRamas.Extremos ReinasComponentes
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2000

/-- En grado dos la firma es la suma axial sin sitios. -/
theorem dos : V 2 (torresLazos 1) = -7/128 := by
  have h := ReinasC2Comparacion.escala.mpr ReinasC2Conjunto.Marca.saldoEntero
  change ((∑ d ∈ ReinasC2Campo.Marca.nudos 2, ReinasPuente.Fondo.escalar d : ℝ) : ℂ) =
    -7/128 at h
  rw [ReinasC2Campo.Marca.escalarV]
  exact_mod_cast h

/-- En el fondo no hay posiciones de sitios. Las aristas ya son
elementales y la captura del nudo cúbico se aplica al grado original. -/
theorem cuboUnico (d : Diagrama) (hv : d.Valido) (hm : d.marca ≠ none)
    (hc : d.coste = 1) (hq : d.q = 0) : d ∈ buenas.image arma := by
  let a : Ficha d := ⟨fun _ => 0, fun _ => elemental⟩
  haveI : IsEmpty (Fin d.q) := ⟨fun i => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt hq)⟩
  have ha : gradoSitios a = 0 := by simp [gradoSitios,a,elemental,longitud]
  have hg := sinNombresCoste a hv ha
  exact captura a hv hm ha (by omega)

theorem reduce :
    V 1 (torresLazos 1) = ∑ u ∈ buenas, valor (torresLazos 1) (arma u) := by
  have h := (sumasFinitas 1 (torresLazos 1)).2.choose_spec
  have hs : buenas.image arma ⊆ (sumasFinitas 1 (torresLazos 1)).2.choose := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    exact (h.1 _).mpr (realizado hu)
  rw [h.2,← sum_subset hs,sum_image inyectiva.injOn]
  intro d hd ho
  obtain ⟨hv,_,hm,hc⟩ := (h.1 d).mp hd
  exact ReinasPuente.Fondo.nulo (fun hq => ho (cuboUnico d hv hm hc hq)) 1

/-- El campo del cálculo cúbico se extiende por cero fuera de las líneas.
En las líneas vivas conserva exactamente las entradas del fondo. -/
theorem restringido :
    Plano (tableroZ (torresLazos 1) (fun _ _ => 0) (origenT (torresLazos 1))) 1 := by
  refine ⟨fun _ _ => rfl, rfl, (torresPlano 1).cuenta, ?_⟩
  let T := torresLazos 1
  intro i j hi hj
  change i.2 ∈ T.lineas i.1 at hi
  change j.2 ∈ T.lineas j.1 at hj
  have vivas (k : ReinasExtraccion.Linea) (hk : k.2 ∈ T.lineas k.1) (F : Fam) :
      k ∈ ReinasMetas.Puertos.lineas T F ↔ k.1 = F := by
    constructor
    · intro h
      obtain ⟨l,_,rfl⟩ := mem_image.mp h
      rfl
    · rintro rfl
      exact mem_image.mpr ⟨k.2,hk,rfl⟩
  change origenT T i j = campoTorres 1 i j
  simp only [origenT,dTorres,filaT,vivas i hi,vivas j hj,(torresPlano 1).escala,campoTorres]
  cases i.1 <;> cases j.1 <;> simp [neg_div,T,torresLazos]

/-- Se suma la marca de identidad y la de campo con el mismo divisor. -/
theorem uno : V 1 (torresLazos 1) = 3/8 := by
  let T := torresLazos 1
  let P := tableroZ T (fun _ _ => 0) (origenT T)
  have hr : ((P.lineas .R).card:ℝ) = P.s :=
    congrArg Nat.cast ((torresPlano 1).cuenta _ (Or.inl rfl))
  have hc : ((P.lineas .C).card:ℝ) = P.s :=
    congrArg Nat.cast ((torresPlano 1).cuenta _ (Or.inr rfl))
  have h := sumaCruda P rfl (show 0 < P.s by change (0:ℝ) < (↑(1:ℕ) : ℝ); norm_num) hr hc
  rw [show P.s = 1 from Nat.cast_one,one_mul] at h
  rw [reduce,← h]
  exact sum_congr rfl fun u hu => valorPlano (torresPlano 1) restringido (realizado hu).1

/-- Segundo coeficiente de la parte marcada del logaritmo del fondo. -/
theorem logDos :
    V 2 (torresLazos 1) - (V 1 (torresLazos 1))^2/2 = -1/8 := by
  rw [dos,uno]
  norm_num

end
end ReinasC2Articulo.MarcaFondo
