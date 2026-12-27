import CatalogoR6B

/-! Catálogo, tercera parte: la suma sobre las columnas legales de un diagrama. -/
namespace FilasR6.Cat
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasMarca
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open ReinasC2Pesos.Ventanas (todos)
open ReinasC2Pesos.Puertos (elige elecciones legal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2600

variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) (D : Diagrama)
  (y : Fin D.q → Fin M.T.n × Fin M.T.n) (l : Fin D.m → ℤ) (m : ℤ)

theorem lineaElige (S : Finset Puerto) (p : Puerto) :
    (elige D S).lineaP M.T y l m p = D.lineaP M.T y l m p := by
  cases p <;> rfl

theorem modoElige (S : Finset Puerto) (b : Fin D.m → Bool) (p : Puerto) :
    modoDe (elige D S) b p = modoDe D b p := by
  cases p <;> rfl

theorem campoElige (S : Finset Puerto) (b : Fin D.m → Bool) (p : Puerto) (t : Perfil) :
    campoB A (elige D S) y l m b p t = campoB A D y l m b p t := by
  unfold campoB
  simp only [lineaElige,modoElige]
  rfl

theorem identElige (S : Finset Puerto) (b : Fin D.m → Bool) (p : Puerto) :
    identB (M:=M) (elige D S) y l m b p = identB D y l m b p := by
  unfold identB
  simp only [lineaElige,modoElige]
  rfl

theorem porEleccion {S : Finset Puerto} (hv : D.Valido) (hs : S ⊆ D.primeros)
    (h2 : (elige D S).Valido) (a g : ℕ) : Red.punto A (elige D S) y l m a g =
    leeL (num (nudos M.T D) * (sube (polSitios M.etiquetas D y) * ∑ b : Fin D.m → Bool, reparto b *
      ((∏ p ∈ S, ∑ t, campoB A D y l m b p t) * ∏ p ∈ D.primeros \ S, identB D y l m b p))) a (g:ℤ) := by
  have he : enlaces (elige D S) = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hc,ho⟩ := mem_filter.mp hp
      have hp' : p ∈ D.primeros := mem_filter.mpr ⟨hp,ho⟩
      rw [ReinasC2Pesos.Puertos.primaria D hv hs hp'] at hc
      by_contra hn
      rw [if_neg hn] at hc
      cases hc
    · intro hp
      obtain ⟨hq,ho⟩ := mem_filter.mp (hs hp)
      exact mem_filter.mpr ⟨hq,by rw [ReinasC2Pesos.Puertos.primaria D hv hs (hs hp),if_pos hp],ho⟩
  have e := porColumna A (D:=elige D S) y l m h2 a g
  rw [he] at e
  refine e.trans ?_
  have e1 : nudos M.T (elige D S) = nudos M.T D := rfl
  have e2 : polSitios M.etiquetas (elige D S) y = polSitios M.etiquetas D y := rfl
  have e3 : (elige D S).primeros = D.primeros := rfl
  rw [e1,e2,e3]
  refine congrArg (fun q => leeL (_ * (_ * q)) a g) (sum_congr rfl fun b _ => congrArg _ ?_)
  exact congrArg₂ (·*·) (prod_congr rfl fun p _ => sum_congr rfl fun t _ => campoElige A D y l m S b p t)
    (prod_congr rfl fun p _ => identElige D y l m S b p)

theorem identIlegal (b : Fin D.m → Bool) (p : Puerto) (h : ¬ legal D p) :
    identB (M:=M) D y l m b p = 0 := by
  have hf (q : Puerto) : (D.lineaP M.T y l m q).1 = D.famP q := by
    cases q <;> simp only [Diagrama.lineaP,Diagrama.famP] <;> split <;> rfl
  unfold identB
  split
  next hl =>
    have h1 : D.famP (D.par p) = D.famP p := by rw [← hf,← hf,hl]
    have h2 : p.esNudo = true ∧ (D.par p).esNudo = true := by
      by_contra hn
      exact h ⟨h1,hn⟩
    generalize D.par p = q at h2
    cases p <;> cases q <;> simp_all [Puerto.esNudo]
    simp only [modoDe]
    split_ifs <;> rfl
  · rfl

/-- Las dos columnas de todos los pares se suman a la vez, con los nudos libres ya repartidos. -/
theorem columna (hv : D.Valido) (a g : ℕ) :
    ∑ S ∈ elecciones D, Red.punto A (elige D S) y l m a g =
    leeL (num (nudos M.T D) * (sube (polSitios M.etiquetas D y) * ∑ b : Fin D.m → Bool, reparto b *
      ∏ p ∈ D.primeros, QC A (rotulo D y l m b p) (rotulo D y l m b (D.par p)))) a (g:ℤ) := by
  have e : ∑ b : Fin D.m → Bool, reparto b *
      ∏ p ∈ D.primeros, QC A (rotulo D y l m b p) (rotulo D y l m b (D.par p)) =
      ∑ S ∈ D.primeros.powerset, ∑ b : Fin D.m → Bool, reparto b *
      ((∏ p ∈ S, ∑ t, campoB A D y l m b p t) * ∏ p ∈ D.primeros \ S, identB D y l m b p) := by
    simp_rw [entradaPar,prod_add,mul_sum]
    exact sum_comm
  rw [e,mul_sum,mul_sum,leeLSuma]
  refine sum_subset_zero_on_sdiff (filter_subset _ _) ?_ ?_
  · intro S hS
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hS
    have hs := mem_powerset.mp h1
    have hn : ¬ (elige D S).Valido := fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
    rw [ReinasC2Pesos.Puertos.validaIff D hv hs] at hn
    push_neg at hn
    obtain ⟨p,hp,hps,hl⟩ := hn
    rw [sum_eq_zero]
    · simp [leeL]
    · intro b _
      rw [prod_eq_zero (mem_sdiff.mpr ⟨hp,hps⟩) (identIlegal D y l m b p hl),mul_zero,mul_zero]
  · intro S hS
    obtain ⟨h1,h2⟩ := mem_filter.mp hS
    exact porEleccion A D y l m hv (mem_powerset.mp h1) h2 a g

end
end FilasR6.Cat
