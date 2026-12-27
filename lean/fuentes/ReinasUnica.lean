import ReinasAnaliticas.Base
import ReinasAnaliticas.Enunciados
import ReinasAnaliticas.EnunciadosEnlace
import ReinasAnaliticas.EnunciadosRecintos
import ReinasAnaliticas.Unicidad
import ReinasUnica.LogMarca
import ReinasUnica.Bloques
import ReinasUnica.Germen
import ReinasUnica.Repartos
import ReinasUnica.Malla

namespace ReinasUnica
open Finset ReinasRecorte ReinasCorrespondencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

open ReinasExtraccion ReinasInserta ReinasMarca ReinasOperador
variable {U : Atomos} {L R C : Finset ℕ} {s J n G N : ℕ}
  {P : ℂ → ℂ} {x : Finset ℕ → ℂ → ℂ} {K r : ℝ}

namespace Canon
open Bloques
abbrev Tipo (N : ℕ) := Bool × Fin (N+1)
def carga (N : ℕ) (m : Bool) (i : ℕ) (d : Tipo N) : Prop := d.1 = m ∧ d.2.val = i
def peso (N : ℕ) (U V : Dos) (d : Tipo N) : Aux :=
  PowerSeries.mk fun g => (d.2.val.factorial:ℂ)*lee (if d.1 then V else U) d.2.val g

theorem unaRaiz {N : ℕ} (m : Bool) (U V : Dos) (i j g : ℕ) (hj : j ≤ N)
    (C : ℕ → Tipo N → Prop) (hc : ∀ d, C i d ↔ carga N m j d) :
    (∑ u, pesoRaiz C (peso N U V) i u g) =
       (j.factorial:ℂ) * lee (if m then V else U) j g := by
  let d : Raices C i := ⟨(m,⟨j,by omega⟩),(hc _).mpr ⟨rfl,rfl⟩⟩
  rw [sum_eq_single_of_mem d (mem_univ _)]
  · change PowerSeries.coeff ℂ g (PowerSeries.mk (fun k =>
      (j.factorial:ℂ) * lee (if m then V else U) j k)) = _
    rw [PowerSeries.coeff_mk]
  · intro y _ h
    obtain ⟨h1,h2⟩ := (hc _).mp y.property
    exact (h (Subtype.ext (Prod.ext h1 (Fin.ext h2)))).elim

/-- Un tipo por tamaño en cada sector, con el peso de la suma conexa.
    Los nombres se reparten entre los bloques, incluso cuando se repiten
    índices físicos. Solo las dos sumas completas se comparan con los sitios. -/
def libre (Y : Serie2) : Aux := PowerSeries.mk (Y 0)
def Coincide (N G : ℕ) (A B : Dos) (Y Z : Serie2) : Prop :=
  (∀ a ≤ N, ∀ g ≤ G, (∑ u, pesoSin N (carga N false) (peso N A B) (libre Y) a u g) =
     (a.factorial:ℂ)*Y a g) ∧
  (∀ a ≤ N, ∀ g ≤ G,
    (∑ u, pesoUna N (carga N false) (carga N true) (peso N A B) (libre Y) a u g) =
     (a.factorial:ℂ)*Z a g)


/-- En el vacío sin inserciones sólo queda el factor libre. Se descarga
    esta fila sin una fórmula para los coeficientes de los campos. -/
theorem sinNombres (N : ℕ) (A B : Dos) (Y : Serie2) (g : ℕ) :
    (∑ u, pesoSin N (carga N false) (peso N A B) (libre Y) 0 u g) =
     ((0:ℕ).factorial:ℂ)*Y 0 g := by
  have hi : indices N 0 = ∅ := by ext i; simp [indices]
  let d : Libres (carga N false) (indices N 0) := ⟨∅,by simp [hi]⟩
  rw [sum_eq_single_of_mem d (mem_univ _)]
  · have he : valor (peso N A B) d = 1 := by
      change (∏ b ∈ (∅ : Finset (Finset (Fin (N+1)) × Tipo N)), peso N A B b.2) = 1
      rw [Finset.prod_empty]
    rw [pesoSin,he,one_mul,Puertos.lectura,libre,PowerSeries.coeff_mk,
      Nat.factorial_zero,Nat.cast_one,one_mul]
  · intro u _ hu
    exfalso
    apply hu
    apply Subtype.ext
    change u.val = ∅
    apply Finset.ext
    intro b
    constructor
    · intro hb
      obtain ⟨⟨i,hᵢ⟩,hs,_⟩ := u.property.1 b hb
      have h := hs hᵢ
      rw [hi] at h
      simp at h
    · intro hb
      simp at hb

theorem cotejoPositivo {A B : Dos} {Y Z : Serie2}
    (h0 : ∀ a, 0 < a → a ≤ N → ∀ g ≤ G,
      (∑ u, pesoSin N (carga N false) (peso N A B) (libre Y) a u g) =
        (a.factorial:ℂ)*Y a g)
    (h1 : ∀ a ≤ N, ∀ g ≤ G,
      (∑ u, pesoUna N (carga N false) (carga N true) (peso N A B) (libre Y) a u g) =
        (a.factorial:ℂ)*Z a g) : Coincide N G A B Y Z := by
  refine ⟨?_,h1⟩
  intro a ha g hg
  rcases Nat.eq_zero_or_pos a with h|h
  · subst a
    exact sinNombres N A B Y g
  · exact h0 a h ha g hg

def cotejo (M : Motor s K) (U : Atomos) (L R C : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (r : ℝ) (N G : ℕ) : Prop :=
  Coincide N G (serieU M (N+3*G)) (serieV M (N+3*G))
    (lado false U L R C x (accion U x) r) (lado true U L R C x (accion U x) r)

def ensambla (M : Motor s K) (h : cotejo M U L R C x r N G) :
    DosSectores M U L R C x r N G where
  vac a := Libres (carga N false) (indices N a)
  una a := Familia (regla N (carga N false) (carga N true) a) (indices N (a+1))
  raiz := Raices (fun i => carga N false (i+1))
  con := Raices (carga N true)
  sin := pesoSin N (carga N false) (peso N (serieU M (N+3*G)) (serieV M (N+3*G)))
    (libre (lado false U L R C x (accion U x) r))
  unaM := pesoUna N (carga N false) (carga N true)
    (peso N (serieU M (N+3*G)) (serieV M (N+3*G))) (libre (lado false U L R C x (accion U x) r))
  ins := pesoRaiz (fun i => carga N false (i+1)) (peso N (serieU M (N+3*G)) (serieV M (N+3*G)))
  mar := pesoRaiz (carga N true) (peso N (serieU M (N+3*G)) (serieV M (N+3*G)))
  cortaI := desmontaInsercion _ _ _ _ _
  cortaM := desmontaMarca _ _ _ _ _ _
  sinPeso := h.1
  unaPeso := h.2
  insPeso := fun i hi g _ => unaRaiz false (serieU M (N+3*G)) (serieV M (N+3*G))
    i (i+1) g hi (fun j => carga N false (j+1)) (fun _ => Iff.rfl)
  marPeso := fun i hi g _ => unaRaiz true (serieU M (N+3*G)) (serieV M (N+3*G))
    i i g hi (carga N true) (fun _ => Iff.rfl)

end Canon


theorem datosUnicos {b ρ B : ℝ}
    (M : Motor s K) (hs : 0 < s) (hb : b*(n:ℝ) ≤ (s:ℝ))
    (hn : ordenInsercion J n ≤ s) (H : FondoAxial U L R C s)
    (ho : OrigenPlano U L R C s x) (hv : ∀ e ∈ U, e.Nonempty)
    (hd : Disco U L x s ρ B) (hc : 32*r*baseDisco ρ B ≤ 1)
    (h : Canon.cotejo M U L R C x r (ordenInsercion J n)
      (ReinasOperador.gradoAux (ordenInsercion J n) J))
    (h0 : P 0 = logPlano s)
    (hp : CampoConexo M P (accion U x) r J (ordenInsercion J n)) :
    DatosRed U L x P r b K J n :=
  datosConstruidos M hs hb hn H ho hv hd hc
    (correspondenciaUnica M H hd.analitica (Canon.ensambla M h) h0 (identificaCampo hp))


theorem realizaUnica {b ρ B : ℝ} {w : Finset ℕ → ℂ → ℂ} {v : ℕ → ℂ → ℂ}
    (M : Motor s K) (hs : 0 < s) (hb : b*(n:ℝ) ≤ (s:ℝ))
    (hn : ordenInsercion J n ≤ s) (H : FondoAxial U L R C s)
    (ho : OrigenPlano U L R C s x)
    (hv : ∀ i ∈ L, AnalyticAt ℂ (v i) 0) (hcal : Calibre U L w x v)
    (hd : Disco U L x s ρ B) (hc : 32*r*baseDisco ρ B ≤ 1)
    (h : Canon.cotejo M U L R C x r (ordenInsercion J n)
      (gradoAux (ordenInsercion J n) J))
    (h0 : P 0 + sumaCampo L v 0 = logPlano s)
    (hp : CampoConexo M (fun z => P z + sumaCampo L v z) (accion U x) r J
      (ordenInsercion J n)) :
    Realiza U L w P r b K J n :=
  ⟨s,M,R,C,v,x,ρ,B,hs,hb,hn,H,ho,hv,hcal,hd,hc,
    correspondenciaUnica M H hd.analitica (Canon.ensambla M h) h0 (identificaCampo hp)⟩

/-- Criterio final con la malla reducida. Las dos transferencias y la
    convergencia afín siguen figurando como hipótesis del teorema. -/
theorem c2MallaFisica (he : ExteriorCampos) (hi : InteriorCampos) (hm : AfinV) :
    ReinasFila.Fisico.ObjetivoFinal :=
  c2PorCorrespondencia he hi (afinVIff.mpr hm)
end
end ReinasUnica
