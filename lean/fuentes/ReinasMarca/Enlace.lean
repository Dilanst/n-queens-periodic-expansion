import ReinasMarca.Componente
import ReinasMarca.Monomios

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
open ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia

variable {U : Atomos} {L R C : Finset ℕ} {s J n G N : ℕ}
  {P : ℂ → ℂ} {x : Finset ℕ → ℂ → ℂ} {K r : ℝ}

/-- La descomposición por la inserción distinguida produce la ecuación
    de derivación del numerador antes de dividir por la serie libre. -/
theorem porComponentes {Ω Γ : ℕ → Type} [∀ i, Fintype (Ω i)] [∀ i, Fintype (Γ i)]
    {Y : ∀ a, Ω a → ℕ → ℂ} {D : ∀ i, Γ i → ℕ → ℂ} {F : ℕ → ℕ → ℂ}
    (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0)
    (hd : Desmonta Y D N G)
    (hz : ∀ a ≤ N, ∀ g ≤ G, (∑ v, Y a v g) =
      (a.factorial:ℂ)*numerador U L R C x P r a g)
    (hf : ∀ i < N, ∀ g ≤ G, (∑ u, D i u g) = ((i+1).factorial:ℂ)*F i g) :
    DerivadaCruda momento (bruta U L x P (cuentaFila R) r) F N G := by
  intro a ha g hg
  have he := componenteMarcada hd hz hf a ha g hg
  rw [sum_range_succ, Nat.sub_self, constanteLibre H hp hx, conmuta (F a), add_comm
      (∑ i ∈ range a, ((i:ℂ)+1) * estrella (F i) (numerador U L R C x P r (a-i)) g)] at he
  simp_rw [extrae H hp hx] at he
  exact he

theorem normalizaCruda {F : ℕ → ℕ → ℂ}
    (h : DerivadaCruda momento (bruta U L x P (cuentaFila R) r) F N G) :
    Recurre (bruta U L x P (cuentaFila R) r) F N G :=
  retiraLibre (by rw [momentoInicial]; exact one_ne_zero) recurrencia (ecuacionDeRed h)

theorem realizaCorrespondencia (M : Motor s K)
    (h0 : P 0 = logPlano s)
    (hd : DerivadaCruda momento (bruta U L x (accion U x) (cuentaFila R) r) (logRed M)
      (ordenInsercion J n) (ReinasOperador.gradoAux (ordenInsercion J n) J))
    (hp : ∀ a < ordenInsercion J n, ((2*r)^(a+1)) •
        coefGermen (relativo P (accion U x)) a = logCampo M J a) :
    Correspondencia M U R L x P r J n :=
  ⟨h0,⟨momento,by rw [momentoInicial]; exact one_ne_zero,recurrencia,hd⟩,hp⟩

/-- Datos de una partición por componentes. Se verifica el peso de
    los objetos finitos, sin prescribir una serie de momentos. -/
structure RedesFisicas (M : Motor s K) (U : Atomos) (L R C : Finset ℕ)
    (x : Finset ℕ → ℂ → ℂ) (r : ℝ) (N G : ℕ) where
  todo : ℕ → Type
  raiz : ℕ → Type
  [ft : ∀ a, Fintype (todo a)]
  [fr : ∀ i, Fintype (raiz i)]
  peso : ∀ a, todo a → ℕ → ℂ
  conexo : ∀ i, raiz i → ℕ → ℂ
  corta : Desmonta peso conexo N G
  todos : ∀ a ≤ N, ∀ g ≤ G, (∑ v, peso a v g) =
    (a.factorial:ℂ)*exponencialMarcada U L R C x (accion U x) r a g
  raices : ∀ i < N, ∀ g ≤ G, (∑ u, conexo i u g) =
    ((i+1).factorial:ℂ)*logRed M i g

theorem porRedes (M : Motor s K) (H : FondoAxial U L R C s)
    (hv : ∀ e ∈ U, e.Nonempty) (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0)
    (W : RedesFisicas M U L R C x r (ordenInsercion J n)
      (ReinasOperador.gradoAux (ordenInsercion J n) J))
    (h0 : P 0 = logPlano s)
    (hp : ∀ a < ordenInsercion J n, ((2*r)^(a+1)) •
        coefGermen (relativo P (accion U x)) a = logCampo M J a) :
    Correspondencia M U R L x P r J n := by
  letI := W.ft
  letI := W.fr
  have ha : AnalyticAt ℂ (accion U x) 0 := Finset.analyticAt_sum (f:=x) U hx
  have h := W.todos
  rw [sumaSinOrden H hv] at h
  exact realizaCorrespondencia M h0 (porComponentes H ha hx W.corta h W.raices) hp

end
end ReinasMarca
