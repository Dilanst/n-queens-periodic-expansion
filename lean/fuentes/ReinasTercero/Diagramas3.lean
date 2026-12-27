import ReinasTercero.Diagramas3P
import ReinasTercero.ArmazonLibre

/-! # Los diagramas de coste uno, como armazones

Los que tienen sitios están en `Diagramas3O` y `Diagramas3P`. Aquí van los que no tienen ninguno: todas sus
etiquetas son libres y su armazón es el de `ArmazonLibre`. Con eso se cierran las dos reducciones. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {D : Diagrama}

/-- La carta sin sitios. -/
def di_nada (D : Diagrama) : di_Carta D where
  d := 0
  fil := fun _ j => j.elim0
  col := fun _ j => j.elim0
  sube := fun j => j.elim0
  corre := fun j => j.elim0

theorem di_nadie (hq : D.q = 0) (i : Fin D.q) : False := by
  have := i.isLt
  omega

theorem di_nadaBuena (hq : D.q = 0) : (di_nada D).Buena :=
  ⟨fun _ i => (di_nadie hq i).elim,fun _ _ => ⟨fun j => j.elim0,fun i => (di_nadie hq i).elim⟩,
    fun _ _ _ => funext fun j => j.elim0,fun _ _ _ j => j.elim0,fun i => (di_nadie hq i).elim⟩

/-- Sin sitios no hay identidades entre ellos, y el exponente es el número de nudos y marca libres. -/
theorem di_nadaExponente (h1 : D.coste = 1) (hq : D.q = 0) :
    D.q + D.k + (if D.marca.isSome then 1 else 0) = Fintype.card (di_V (di_nada D)) + 1 := by
  have hr : D.rango = 0 := by
    have b := ct_W_dim (Submodule.span ℝ D.Ecu)
    have c : Fintype.card D.Coord = 0 := by
      simp only [Coord,Fintype.card_prod,Fintype.card_fin,hq,zero_mul]
    unfold Diagrama.rango
    omega
  have hx := xb_xd D
  have e : Fintype.card (di_V (di_nada D)) = 0 + (D.f + D.xd) := by
    rw [Fintype.card_sum,Fintype.card_fin,di_cuantas]; rfl
  rw [e]
  unfold Diagrama.coste at h1
  split_ifs at hx ⊢ <;> omega

/-- La familia de cada etiqueta. -/
def di_famV (D : Diagrama) : di_V (di_nada D) → Fam := Sum.elim (fun _ => .R) di_famL

/-- Sin sitios, los extremos de cada enlace son etiquetas libres. -/
theorem di_extremosNada (hv : D.Valido) (hq : D.q = 0) (p : {p // p ∈ di_campos D}) :
    ∃ v : di_V (di_nada D) × di_V (di_nada D),
      di_enlace (di_nada D) p.1 = (al_raya (di_famV D) v.1,al_raya (di_famV D) v.2) := by
  have r {p : Puerto} (hp : p ∈ D.Puertos) : ∃ v, di_raya (di_nada D) p = al_raya (di_famV D) v := by
    rcases di_clase hv (K := di_nada D) hp with ⟨i,-⟩ | ⟨l,e⟩
    · exact (di_nadie hq i).elim
    · refine ⟨.inr l,e.trans ?_⟩
      unfold al_raya di_sola
      refine congrArg (Raya.mk (di_famL l)) (funext fun u => ?_)
      by_cases h : u = .inr l
      · subst h; rw [Pi.single_eq_same]; exact (di_dentroDe _ _).symm
      · rw [Pi.single_eq_of_ne h]; exact (di_fuera h _).symm
  obtain ⟨a,ha,b,hb,e,-⟩ := di_extremos (K := di_nada D) hv p
  obtain ⟨v,hv'⟩ := r ha
  obtain ⟨w,hw⟩ := r hb
  exact ⟨(v,w),by rw [e,hv',hw]⟩

/-- Los diagramas sin sitios sólo ven la paridad. -/
theorem di_sinSitios (hA : LeyArmazon) (hv : D.Valido) (h1 : D.coste = 1) (hq : D.q = 0) :
    Pares 3 (valorN 1 D) := by
  choose en hen using di_extremosNada hv hq
  let V := di_V (di_nada D)
  let B : Armazon := al_armazon (di_famV D) [] (univ : Finset V).toList [] en fun _ _ => 1
  have hB : Pares 3 B.total := al_pares hA (fun p hp => absurd hp List.not_mem_nil)
    (fun v => Or.inl (mem_toList.mpr (mem_univ v))) (fun W hW => absurd hW List.not_mem_nil) (regularCte _ _)
  refine (hB.escala (di_cte D)).desde (N := 1) fun n hn => ?_
  rw [di_valorTotal (ma := []) hv (di_nadaBuena hq) (di_nadaExponente h1 hq) hn]
  congr 1
  have hd (x : V → ℤ) : (di_red (di_nada D) []).dentro n x ↔
      (al_red (di_famV D) [] (univ : Finset V).toList []).dentro n x := by
    rw [di_dentro,al_dentro]
    constructor
    · rintro ⟨-,b⟩
      refine ⟨fun p hp => absurd hp List.not_mem_nil,fun v _ => ?_⟩
      rcases v with j | l
      · exact j.elim0
      · exact b l
    · rintro ⟨-,b⟩
      exact ⟨fun i => (di_nadie hq i).elim,
        fun l => b (.inr l) (mem_toList.mpr (mem_univ _))⟩
  have hp (x : V → ℤ) : di_peso (di_nada D) tablaRaiz n x = 1 :=
    prod_eq_one fun i _ => (di_nadie hq i).elim
  change (1/(n:ℝ))^Fintype.card V * ∑ x ∈ cajaT V 2 n, (if (di_red (di_nada D) []).dentro n x then
      di_peso (di_nada D) tablaRaiz n x *
        ∏ p : {p // p ∈ di_campos D}, campoN n x (di_enlace (di_nada D) p.1) else 0) =
    (1/(n:ℝ))^Fintype.card V * ∑ x ∈ cajaT V 2 n,
      if (al_red (di_famV D) [] (univ : Finset V).toList []).dentro n x then 1 * ∏ p : {p // p ∈ di_campos D},
        campoN n x (al_raya (di_famV D) (en p).1,al_raya (di_famV D) (en p).2) else 0
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [hp]
  refine if_congr (hd x) ?_ rfl
  rw [prod_congr rfl fun p _ => by rw [hen p]]

/-- LAS DOS REDUCCIONES. Todo diagrama de coste uno que no sea una de las doce parejas sólo ve la paridad. -/
theorem reduccionDiagramasArmazon : ReduccionDiagramasArmazon := by
  intro hA hM hF D hv hc h1 hno
  rcases Nat.eq_zero_or_pos D.q with hq | hq
  · exact di_sinSitios hA hv h1 hq
  · exact di_conSitios hA hM hF hv hc h1 hq hno

end
end ReinasTercero
#check (ReinasTercero.reduccionDiagramasArmazon : ReinasTercero.ReduccionDiagramasArmazon)
#check (ReinasTercero.reduccionRestoArmazon : ReinasTercero.ReduccionRestoArmazon)
#print axioms ReinasTercero.reduccionDiagramasArmazon
#print axioms ReinasTercero.reduccionRestoArmazon
