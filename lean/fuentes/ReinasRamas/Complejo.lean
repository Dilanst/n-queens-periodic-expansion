import ReinasFibras.Paso

/-! Estimación puntual de todo el catálogo complejo. El tablero de
dominación sirve sólo para la norma. Al tomar la cota no se identifica
el signo del peso trasladado con el de la correspondiente figura real. -/
namespace ReinasRamas.Catalogo
open Finset ReinasCoste ReinasExtraccion ReinasComponentes ReinasUnica
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2000

variable {T : Tablero} {K : ℝ} {x : SitiosZ T} {d : AristasZ} {z : ℂ}

structure Control (K : ℝ) (x : SitiosZ T) (d : AristasZ) (z : ℂ) : Prop where
  grande : 1 ≤ K
  escala : 1 ≤ T.s
  lado : (T.n:ℝ) ≤ K*T.s
  lineas : ∀ F, ((T.lineas F).card:ℝ) ≤ K*T.s
  masas : ∀ F i j, ‖x F i j z‖ ≤ K/T.s
  campo : ∀ i j, ‖d i j z‖ ≤ K/T.s

def punto (K : ℝ) (x : SitiosZ T) (d : AristasZ) (z : ℂ) : Campos (techoTablero T K) :=
  ⟨fun F i j => atomoPaq (x F i j z),fun i j => atomoPaq (d i j z)⟩

theorem domina (h : Control K x d z) : Dominados (punto K x d z) := by
  have hp : 0 ≤ K / T.s := div_nonneg (zero_le_one.trans h.grande) (zero_le_one.trans h.escala)
  constructor
  · intro F i j
    simpa only [punto,cargaAtomo,techoTablero,abs_of_nonneg hp] using h.masas F i j
  · intro i j
    simpa only [punto,cargaAtomo,techoTablero,abs_of_nonneg hp] using h.campo i j

variable (K : ℝ) (D : Diagrama) (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (mu : ℤ) (x : SitiosZ T) (d : AristasZ) (z : ℂ)

theorem porPuerto (p : Puerto) :
    ‖parZ D pos lam mu d p z‖ =
      carga (parAbierto (punto K x d z) D pos lam mu p) := by
  unfold parZ parAbierto Diagrama.entrada
  cases D.tipo p <;> cases p.esNudo <;> cases (D.par p).esNudo <;>
    simp only [punto,cargaAtomo,cargaEscala,norm_mul] <;> rfl

theorem porAsignacion :
    ‖terminoZ D pos lam mu x d z‖ =
      carga (terminoAbierto (punto K x d z) D pos lam mu) := by
  unfold terminoZ terminoAbierto
  rw [cargaEscala,cargaCruza,cargaProd,cargaProd,norm_mul,norm_mul,norm_prod,norm_prod]
  congr 2
  · exact prod_congr rfl fun i _ => (cargaAtomo _).symm
  · exact prod_congr rfl fun p _ => porPuerto K D pos lam mu x d z p

theorem porFigura :
    ‖contraccionZ D x d z‖ ≤ carga (redAbierta (punto K x d z) D) := by
  unfold contraccionZ redAbierta
  rw [cargaEscala,norm_mul,cargaUne]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [cargaUne]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  rw [cargaUne]
  exact (norm_sum_le _ _).trans (sum_le_sum fun u _ => (porAsignacion K D p l u x d z).le)

def tope (K : ℝ) (D : Diagrama) :=
  K ^ (D.q + D.k + 1 + D.f + (2*D.q - D.rango))

variable {K x d z}

theorem contraccion (h : Control K x d z) (hv : D.Valido) {j : ℕ} (hc : D.coste = j) :
    ‖contraccionZ D x d z‖ ≤ tope K D * T.s ^ (-(j:ℤ)) := by
  refine (porFigura K D x d z).trans ?_
  have he := cargaRedPrevia (punto K x d z) D hv h.grande
    (techoAcotado T h.grande h.escala h.lado h.lineas) (domina h)
  rw [hc] at he
  exact he

def modelo : Tablero := ⟨0,fun _ => ∅,fun _ _ => 0,fun _ _ => 0,1⟩

def precioU (K : ℝ) (j : ℕ) := ∑ D ∈ (sumasFinitas j modelo).1.choose, tope K D
def precioV (K : ℝ) (j : ℕ) := ∑ D ∈ (sumasFinitas j modelo).2.choose, tope K D

theorem dosSumas (h : Control K x d z) (j : ℕ) :
    ‖UZ x d j z‖ ≤ precioU K j * T.s ^ (-(j:ℤ)) ∧
    ‖VZ x d j z‖ ≤ precioV K j * T.s ^ (-(j:ℤ)) := by
  have u : (sumasFinitas j T).1.choose = (sumasFinitas j modelo).1.choose :=
    Finset.ext fun D => ((sumasFinitas j T).1.choose_spec.1 D).trans
      ((sumasFinitas j modelo).1.choose_spec.1 D).symm
  have v : (sumasFinitas j T).2.choose = (sumasFinitas j modelo).2.choose :=
    Finset.ext fun D => ((sumasFinitas j T).2.choose_spec.1 D).trans
      ((sumasFinitas j modelo).2.choose_spec.1 D).symm
  constructor
  · unfold UZ conjuntoZ precioU
    rw [u,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun G hG => ?_)
    obtain ⟨hv,_,_,he⟩ := ((sumasFinitas j modelo).1.choose_spec.1 G).mp hG
    exact contraccion G h hv he
  · unfold VZ conjuntoZ precioV
    rw [v,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun G hG => ?_)
    obtain ⟨hv,_,_,he⟩ := ((sumasFinitas j modelo).2.choose_spec.1 G).mp hG
    exact contraccion G h hv he

theorem sinEscala {p a : ℝ} {j : ℕ} (hs : 1 ≤ a) {y : ℂ}
    (hy : ‖y‖ ≤ p * a ^ (-(j:ℤ))) : ‖y‖ ≤ p := by
  have ha : 0 < a := one_pos.trans_le hs
  have hp := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hy)
    (zpow_pos ha (-(j:ℤ)))
  apply hy.trans
  rw [zpow_neg,zpow_natCast]
  exact mul_le_of_le_one_right hp (inv_le_one_of_one_le₀ (one_le_pow₀ hs))

def precioLista (K : ℝ) (l : List ℕ) := (l.map (precioV K)).prod

theorem porLista (h : Control K x d z) (l : List ℕ) :
    ‖cadenas (VZ x d) l z‖ ≤ precioLista K l := by
  induction l with
  | nil => simp [cadenas,precioLista]
  | cons j l ih =>
    rw [cadenas,norm_mul,precioLista,List.map_cons,List.prod_cons]
    exact mul_le_mul (sinEscala h.escala (dosSumas h j).2) ih (norm_nonneg _)
      ((norm_nonneg _).trans (sinEscala h.escala (dosSumas h j).2))

theorem porListas (h : Control K x d z) (ll : List (List ℕ)) :
    ‖(ll.map fun l => cadenas (VZ x d) l z).sum‖ ≤ (ll.map (precioLista K)).sum := by
  induction ll with
  | nil => simp
  | cons l ll ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (porLista h l) ih)

def precio (K : ℝ) (J : ℕ) := ∑ j ∈ range (J+1),
  (precioU K j + ∑ p ∈ Icc 1 j, ‖(-1:ℂ)^(p-1)/(p:ℂ)‖ *
    ((composiciones p j).map (precioLista K)).sum)

theorem todos (h : Control K x d z) (J : ℕ) :
    ‖lazosZ x d J z‖ ≤ precio K J := by
  unfold lazosZ campoOrden precio
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  unfold filaCampo
  refine (norm_add_le _ _).trans (add_le_add (sinEscala h.escala (dosSumas h j).1) ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (porListas h _) (norm_nonneg _)

end
end ReinasRamas.Catalogo
