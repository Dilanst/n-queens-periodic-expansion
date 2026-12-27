import ReinasC2Respuesta.Compresion

/-! Los márgenes eliminan los contactos simples. Sobreviven el diagonal
de las vacantes y la multiplicidad de las líneas comunes después de la primera.
Se aplica en los dos órdenes de derivación y con las dos fuentes. -/
namespace ReinasC2Respuesta.Choques
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma
open ReinasC2Radios.Firma (amplitud vertical ejes reparte)
open ReinasC2Comparacion.Respuestas
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasEnlace.General (selloN)
open ReinasFibras.Insercion (disponibles)
open Raiz
open ReinasC2Conjunto.Pares
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 3600

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


open Fuente
open Compresion (margen peso marcaNormal)

include Y in
theorem choque {e z : At} (he : e ∈ activos n D L) (hz : z ∈ activos n D L) :
    ¬ juntos n D L e z ↔ 0 < (e ∩ z).card := by
  have h := ReinasFibras.Insercion.vetoEsChoque Y.H (ReinasFibras.Insercion.uno Y.H he) hz
  have hp : z ∈ fibrasFila (catalogo n D) L := hz
  simp only [ReinasFibras.Insercion.vetos,mem_sdiff,hp,true_and,mem_singleton,
    exists_eq_left] at h
  unfold juntos
  rw [h,card_pos]
  constructor
  · rintro (heq|hh)
    · subst e
      rw [inter_self]
      by_cases hh : Fuente.cuenta R z = 0
      · rw [← card_pos, Margenes.sola Y hz hh]; decide
      · obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hh : 0 < (z ∩ R).card)
        exact ⟨j,(mem_inter.mp hj).1⟩
    · by_contra hf
      exact hh (disjoint_left.mpr fun i hi hj => hf ⟨i,mem_inter.mpr ⟨hj,hi⟩⟩)
  · rintro ⟨j,hj⟩
    exact Or.inr fun hd => disjoint_left.mp hd (mem_inter.mp hj).2 (mem_inter.mp hj).1

def libre (R : Finset ℕ) (e : At) : ℂ := if Fuente.cuenta R e = 0 then 1 else 0

theorem anula (k i : ℕ) (f : At → ℂ) :
    Red.proyecta Y k i (fun e z => f e * ((e ∩ z).card : ℂ)) = 0 := by
  unfold Red.proyecta
  refine sum_eq_zero fun e he => ?_
  dsimp only
  have hl : e ⊆ L := (mem_filter.mp he).2
  have hh (z : At) : ((e ∩ z).card : ℂ) =
      ∑ j ∈ e, if j ∈ z then (1 : ℂ) else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [hh,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  simp only [← mul_sum]
  have h : (∑ z ∈ activos n D L, amplitud Y i z *
      (f e * (if j ∈ z then (1 : ℂ) else 0))) = 0 := by
    simp_rw [mul_left_comm (amplitud Y i _) (f e)]
    rw [← mul_sum]
    simp only [mul_ite,mul_one,mul_zero,margen Y j (hl hj) i]
  rw [h,mul_zero]

theorem derecha (k i : ℕ) (f : At → ℂ) :
    Red.proyecta Y k i (fun e z => f z * ((e ∩ z).card : ℂ)) = 0 := by
  have t := anula Y i k f
  unfold Red.proyecta at t ⊢
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun z _ => sum_congr rfl fun e _ => ?_) t
  dsimp only
  rw [inter_comm e z,mul_left_comm]

def sobra (k i : ℕ) : ℂ :=
  Red.proyecta Y k i fun e z => (((e ∩ z).card - 1 : ℕ) : ℂ)

include Y in
theorem simple {e z : At} (he : e ∈ activos n D L)
    (h : 0 < (e ∩ z).card) (h0 : Fuente.cuenta R e = 0) : (e ∩ z).card = 1 := by
  have h' : (e ∩ z).card ≤ e.card := card_le_card inter_subset_left
  rw [Margenes.sola Y he h0] at h'
  exact Nat.le_antisymm h' h


/-- No se requiere enumerar los cruces de vacantes. -/
theorem vacantes (k i : ℕ) :
    peso Y 0 k i = ∑ e ∈ activos n D L,
      if Fuente.cuenta R e = 0 then amplitud Y k e * amplitud Y i e else 0 := by
  unfold peso Red.proyecta
  refine sum_congr rfl fun e he => ?_
  dsimp only
  by_cases h : Fuente.cuenta R e = 0
  · have hc := Margenes.sola Y he h
    have hv : ¬ juntos n D L e e := (choque Y he he).mpr (by rw [inter_self,hc]; decide)
    rw [sum_eq_single_of_mem e he,if_pos h]
    · simp [hv,h]
    intro z hz hn
    by_cases h' : Fuente.cuenta R z = 0
    · have ha : juntos n D L e z := by
        by_contra hf
        obtain ⟨j,hj⟩ := card_pos.mp ((choque Y he hz).mp hf)
        obtain ⟨u,hu⟩ := card_eq_one.mp hc
        obtain ⟨v,hv'⟩ := card_eq_one.mp (Margenes.sola Y hz h')
        obtain ⟨hj1,hj2⟩ := mem_inter.mp hj
        rw [hu,mem_singleton] at hj1
        rw [hv',mem_singleton] at hj2
        exact hn (by rw [hu,hv',← hj1,← hj2])
      simp [ha]
    simp [h,h']
  · simp [h]

theorem excedente (k i : ℕ) :
    sobra Y k i =
      ∑ e ∈ activos n D L, ∑ z ∈ activos n D L with 2 ≤ (e ∩ z).card,
       amplitud Y k e * (amplitud Y i z * (((e ∩ z).card - 1 : ℕ) : ℂ)) := by
  unfold sobra Red.proyecta
  refine sum_congr rfl fun e _ => ?_
  symm
  apply sum_filter_of_ne
  intro z _ hz
  exact le_of_not_gt fun hh => hz (by simp [show (e ∩ z).card - 1 = 0 by omega])

theorem dos (k i : ℕ) : peso Y 0 k i + peso Y 0 k i + peso Y 1 k i = 0 := by
  have t := add_eq_zero_iff_eq_neg.mpr
    (show Red.proyecta Y k i (fun e z => libre R e * ((e ∩ z).card : ℂ)) =
       -Red.proyecta Y k i (fun e z => libre R z * ((e ∩ z).card : ℂ)) by
      rw [anula,derecha,neg_zero])
  refine Eq.trans ?_ t
  simp only [peso, Red.proyecta,← sum_add_distrib]
  refine sum_congr rfl fun e he => sum_congr rfl fun z hz => ?_
  unfold libre
  have ha : Fuente.cuenta R e ≤ 1 := (Y.H.ejes e he).2
  have hb : Fuente.cuenta R z ≤ 1 := (Y.H.ejes z hz).2
  by_cases h : juntos n D L e z
  · have ht : (e ∩ z).card = 0 := by
      have hn : ¬ 0 < (e ∩ z).card := fun h' => (choque Y he hz).mpr h' h
      omega
    simp [ht,h]
  have ht := (choque Y he hz).mp h
  by_cases h1 : Fuente.cuenta R e = 0
  · have hc := simple Y he ht h1
    rcases (show Fuente.cuenta R z = 0 ∨ Fuente.cuenta R z = 1 by omega) with h2|h2 <;>
      simp [h,h1,h2,hc]
  have he1 : Fuente.cuenta R e = 1 := by omega
  by_cases h2 : Fuente.cuenta R z = 0
  · have hc := simple Y hz (z:=e) (by rwa [inter_comm]) h2
    rw [inter_comm z e] at hc
    simp [h,he1,h2,hc]
  simp [h,he1,show Fuente.cuenta R z = 1 by omega]

theorem todos (k i : ℕ) :
    peso Y 0 k i + peso Y 1 k i + peso Y 2 k i + sobra Y k i = 0 := by
  have t := anula Y k i (fun _ => 1)
  refine Eq.trans ?_ t
  simp only [peso,sobra,Red.proyecta,← sum_add_distrib,one_mul]
  refine sum_congr rfl fun e he => sum_congr rfl fun z hz => ?_
  have ht : Fuente.cuenta R e + Fuente.cuenta R z ≤ 2 :=
    Nat.add_le_add (Y.H.ejes e he).2 (Y.H.ejes z hz).2
  by_cases h : juntos n D L e z
  · have hh : (e ∩ z).card = 0 := by
      have hn : ¬ 0 < (e ∩ z).card := fun h' => (choque Y he hz).mpr h' h
      omega
    simp [hh,h]
  have hu := (choque Y he hz).mp h
  have hq : Fuente.cuenta R e + Fuente.cuenta R z = 0 ∨ Fuente.cuenta R e + Fuente.cuenta R z = 1 ∨
     Fuente.cuenta R e + Fuente.cuenta R z = 2 := by omega
  rcases hq with hq|hq|hq <;> simp [h,hq,Nat.cast_sub hu] <;> ring

def precio (F : ℕ → Aux) (k i g : ℕ) : ℂ :=
  sobra Y k i * PowerSeries.coeff ℂ g (F 2) -
    peso Y 0 k i * (PowerSeries.coeff ℂ g (F 0) - 2*PowerSeries.coeff ℂ g (F 1) +
       PowerSeries.coeff ℂ g (F 2))

theorem reduce (F : ℕ → Aux) (k i g : ℕ) :
    Compresion.valor Y F k i g = precio Y F k i g := by
  unfold Compresion.valor precio
  linear_combination
    (PowerSeries.coeff ℂ g (F 2) - PowerSeries.coeff ℂ g (F 1)) * dos Y k i -
     PowerSeries.coeff ℂ g (F 2) * todos Y k i

theorem inicioU (hn : 1 < ordenInsercion J n) (g : ℕ) :
    lado Y (ReinasC2Conjunto.Pares.ordinaria Y) (redU Y 1 g) 1 g =
      precio Y Fuente.normal 0 0 g - Red.proyecta Y 0 0 (Red.nucleoU Y g) := by
  rw [Compresion.cotejoU Y hn,reduce]

theorem inicioV (hn : 1 < ordenInsercion J n) (g : ℕ) :
    lado Y (ReinasC2Conjunto.Pares.marcada Y) (redV Y 1 g) 1 g =
      precio Y marcaNormal 0 0 g - Red.proyecta Y 0 0 (Red.nucleoV Y g) := by
  rw [Compresion.cotejoV Y hn,reduce]

def serie (F : ℕ → Aux) (k i : ℕ) : Aux :=
  PowerSeries.C ℂ (sobra Y k i) * F 2 -
    PowerSeries.C ℂ (peso Y 0 k i) * (F 0 - 2*F 1 + F 2)

theorem leeSerie (F : ℕ → Aux) (k i g : ℕ) :
    PowerSeries.coeff ℂ g (serie Y F k i) = precio Y F k i g := by
  simp only [serie,precio,map_sub,PowerSeries.coeff_C_mul,two_mul,map_add]

theorem soloDos (k i : ℕ) : sobra Y k i - peso Y 0 k i = -peso Y 2 k i := by
  linear_combination todos Y k i - dos Y k i

theorem factorial (k i : ℕ) :
    serie Y Fuente.fact k i =
      PowerSeries.C ℂ (sobra Y k i) -
       PowerSeries.C ℂ (peso Y 2 k i) * (Fuente.fact 2 - 1) := by
  have h := congrArg (PowerSeries.C ℂ) (soloDos Y k i)
  rw [map_sub,map_neg] at h
  rw [serie,Fuente.factUno (show 0 ≤ 1 by decide),Fuente.factUno (show 1 ≤ 1 by decide),
    show PowerSeries.C ℂ (peso Y 2 k i) =
      -(PowerSeries.C ℂ (sobra Y k i) - PowerSeries.C ℂ (peso Y 0 k i)) from
      by rw [h,neg_neg]]
  ring

theorem sumaFuentes (k i : ℕ) :
    serie Y marcaNormal k i + Fuente.escala * serie Y Fuente.normal k i =
      Fuente.escala * (PowerSeries.C ℂ (sobra Y k i) -
        PowerSeries.C ℂ (peso Y 2 k i) * (Fuente.fact 2 - 1)) := by
  rw [← factorial]
  unfold serie marcaNormal
  ring

theorem positivo (k i g : ℕ) (hg : g ≠ 0) :
    precio Y Fuente.fact k i g = -peso Y 2 k i := by
  rw [precio,Fuente.factUno (show 0 ≤ 1 by decide),Fuente.factUno (show 1 ≤ 1 by decide),
    Fuente.factDos,PowerSeries.coeff_one]
  simpa [hg,Ne.symm hg] using soloDos Y k i

end
end ReinasC2Respuesta.Choques
