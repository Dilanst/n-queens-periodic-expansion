import ReinasRealiza

namespace ReinasUnion.Identidad
open ReinasEnlace
open ReinasEnlace.General (fondo sello fondoN selloN barre)
open ReinasEmpareja ReinasNexos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
open ReinasRamas
open Balance (motor pares)
open ReinasFirmada.Cierre ReinasMetas
open ReinasRetorno.Cierre (precio ordinario)
open ReinasFisica ReinasFisica.Cierre
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 2500
variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


/-- La división por el fondo se elimina simultáneamente en todos los
índices requeridos. La segunda coordenada puede valer cero. -/
theorem cancela (F X Z : Serie2) (hF : F 0 0 = 1) (N G : ℕ)
    (h : ∀ a < N, ∀ g ≤ G, prodZ X F a g = prodZ Z F a g) :
    ∀ a < N, ∀ g ≤ G, X a g = Z a g := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ia =>
    intro ha g
    induction g using Nat.strong_induction_on with
    | h g ig =>
      intro hg
      have h₁ := h a ha g hg
      unfold prodZ at h₁
      have h₂ : (∑ i ∈ range a, estrella (X i) (F (a-i)) g) =
          ∑ i ∈ range a, estrella (Z i) (F (a-i)) g := by
        refine sum_congr rfl fun i hi => ?_
        unfold estrella
        refine sum_congr rfl fun j hj => ?_
        rw [ia i (mem_range.mp hi) (lt_trans (mem_range.mp hi) ha) j
          ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hg)]
      rw [sum_range_succ,sum_range_succ,h₂,Nat.sub_self] at h₁
      have h₃ := add_left_cancel h₁
      unfold estrella at h₃
      have h₄ : (∑ j ∈ range g, X a j * F 0 (g-j)) =
          ∑ j ∈ range g, Z a j * F 0 (g-j) := by
        refine sum_congr rfl fun j hj => ?_
        rw [ig j (mem_range.mp hj) ((mem_range.mp hj).le.trans hg)]
      rw [sum_range_succ,sum_range_succ,h₄,Nat.sub_self,hF,mul_one,mul_one] at h₃
      exact add_left_cancel h₃

theorem unidad : fondo Y 0 0 = 1 := by rw [← General.sin,Balance.origen]

theorem ceroV (a : ℕ) : selloN Y a 0 = 0 := by
  have hz (i : ℕ) : sello Y i 0 = 0 := by rw [← General.con,marcaCero]
  have h (l i : ℕ) : barre (fondo Y) (sello Y) l i 0 = 0 := by
    induction l generalizing i with
    | zero => rfl
    | succ l ih => simp [barre,prodZ,estrella,ih,hz]
  exact h _ _

theorem inicioU : fondoN Y 1 0 = 2 * fondo Y 2 0 := by
  have he := (General.leyes Y 1 0).1
  have h0 := (General.sinLineal Y 0).1
  norm_num [prodZ,estrella,sum_range_succ,h0,unidad] at he
  exact he

theorem rectaU :
    fondoN Y 1 1 = 2*fondo Y 2 1 - 2*fondo Y 2 0 * fondo Y 0 1 := by
  have he := (General.leyes Y 1 1).1
  norm_num [prodZ,estrella,sum_range_succ,(General.sinLineal Y 0).1,
    (General.sinLineal Y 1).1,inicioU,unidad] at he
  linear_combination he

theorem origenV : selloN Y 0 1 = sello Y 0 1 := by
  have he := (General.leyes Y 0 1).2
  simpa [prodZ,estrella,sum_range_succ,ceroV,unidad] using he

theorem dosV :
    selloN Y 2 1 = sello Y 2 1 - sello Y 0 1 * fondo Y 2 0 := by
  have he := (General.leyes Y 2 1).2
  norm_num [prodZ,estrella,sum_range_succ,ceroV,origenV,(General.sinLineal Y 1).2,unidad] at he
  linear_combination he

def ordinaria (a g : ℕ) : ℂ :=
  ((a:ℂ)+1) * lee (serieU (motor Y) (a+1+3*g)) (a+1) g

def marcada (a g : ℕ) : ℂ :=
  lee (serieV (motor Y) (a+3*g)) a g

/-- Valores explícitos de las excepciones de coste bajo. Ninguna
lectura del candidato se define por división de la serie de las inserciones. -/
def libre (a g : ℕ) : ℂ :=
  if a = 0 then 0 else
  if a = 1 ∧ g = 1 then 2*fondo Y 2 1 - 2*fondo Y 2 0*fondo Y 0 1
  else ordinaria Y a g

def conMarcaU (a g : ℕ) : ℂ :=
  if g = 0 ∨ a = 1 then 0 else
  if a = 0 ∧ g = 1 then sello Y 0 1 else
  if a = 2 ∧ g = 1 then sello Y 2 1 - sello Y 0 1*fondo Y 2 0
  else marcada Y a g

def Leyes : Prop :=
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, prodZ (libre Y) (fondo Y) a g = ((a:ℂ)+1) * fondo Y (a+1) g) ∧
  (∀ a ≤ N, ∀ g ≤ G, prodZ (conMarcaU Y) (fondo Y) a g = sello Y a g)

theorem todas : Leyes Y ↔
    (∀ a < ordenInsercion J n, ∀ g ≤ gradoAux (ordenInsercion J n) J,
      fondoN Y a g = libre Y a g) ∧
    (∀ a ≤ ordenInsercion J n, ∀ g ≤ gradoAux (ordenInsercion J n) J,
      selloN Y a g = conMarcaU Y a g) := by
  constructor
  · rintro ⟨hu,hv⟩
    exact ⟨cancela (fondo Y) (fondoN Y) (libre Y) (unidad Y) (ordenInsercion J n) (gradoAux (ordenInsercion J n) J) (fun a ha g hg =>
      (General.leyes Y a g).1.trans (hu a ha g hg).symm),
      fun i hi j hj => cancela (fondo Y) (selloN Y) (conMarcaU Y) (unidad Y) (ordenInsercion J n + 1) (gradoAux (ordenInsercion J n) J) (fun a ha g hg =>
      (General.leyes Y a g).2.trans (hv a (Nat.le_of_lt_succ ha) g hg).symm) i (Nat.lt_succ_of_le hi) j hj⟩
  rintro ⟨hu,hv⟩
  constructor
  · intro a ha g hg
    refine Eq.trans ?_ (General.leyes Y a g).1
    unfold prodZ estrella
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [hu i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) ha)
      j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hg)]
  intro a ha g hg
  refine Eq.trans ?_ (General.leyes Y a g).2
  unfold prodZ estrella
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [hv i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans ha)
    j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hg)]

def Lineales : Prop :=
  let N := ordenInsercion J n
  let G := gradoAux N J
  0 < N → ∀ g ∈ Icc 2 G, ordinaria Y 0 g = 0 ∧ marcada Y 1 g = 0

theorem criterio : General.resto Y ↔ Leyes Y ∧ Lineales Y := by
  rw [todas]
  constructor
  · rintro ⟨hu,hp,hv⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a ha g hg
      rw [libre]
      split
      · subst a; exact (General.sinLineal Y g).1
      split
      · rename_i h
        rcases h with ⟨rfl,rfl⟩
        exact rectaU Y
      by_cases h1 : g = 1
      · subst g
        exact (hp hg a ha (by omega)).1
      by_cases h2 : a = 1 ∧ g = 0
      · rcases h2 with ⟨rfl,rfl⟩
        exact (General.sinCociente Y 1 0).mp (ReinasSaldo.Fila.par Y ha)
      by_cases h3 : a = 2 ∧ g = 0
      · rcases h3 with ⟨rfl,rfl⟩
        exact (General.sinCociente Y 2 0).mp
          (ReinasEnlace.Triple.desdeUniversal Y ha ReinasRealiza.Cuentas.universal)
      exact hu a ha g hg h1 (by omega) (by omega) (by omega)
    · intro a ha g hg
      rw [conMarcaU]
      split
      · rename_i h
        rcases h with rfl|rfl
        · exact ceroV Y a
        exact (General.sinLineal Y g).2
      split
      · rename_i h
        rcases h with ⟨rfl,rfl⟩
        exact origenV Y
      split
      · rename_i h
        rcases h with ⟨rfl,rfl⟩
        exact dosV Y
      by_cases h1 : g = 1
      · subst g
        cases a with
        | zero => omega
        | succ a => exact (hp hg a ha (by omega)).2
      exact hv a ha g (mem_Icc.mpr ⟨by omega,hg⟩)
    · intro hn g hg
      obtain ⟨hg₁,hg₂⟩ := mem_Icc.mp hg
      exact ⟨(hu 0 hn g hg₂ (by omega) (by omega) (by omega) (by omega)).symm.trans
        (General.sinLineal Y g).1,
        (hv 1 hn g hg).symm.trans (General.sinLineal Y g).2⟩
  rintro ⟨⟨hu,hv⟩,hl⟩
  refine ⟨?_,?_,?_⟩
  · intro a ha g hg hne hpos _ _
    rw [hu a ha g hg,libre]
    split
    · subst a
      exact (hl ha g (mem_Icc.mpr ⟨by omega,hg⟩)).1.symm
    rw [if_neg (by omega)]
    rfl
  · intro hg a ha h
    rw [hu a ha 1 hg,hv (a+1) ha 1 hg,libre,conMarcaU,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact ⟨rfl,rfl⟩
  intro a ha g hg
  obtain ⟨hg₁,hg₂⟩ := mem_Icc.mp hg
  rw [hv a ha g hg₂,conMarcaU]
  by_cases h : a = 1
  · subst a
    rw [if_pos (by omega)]
    exact (hl ha g hg).2.symm
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

end
end ReinasUnion.Identidad

