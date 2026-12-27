import ReinasC2Filas

/-! Apéndice C, contracción de dos copias de la misma casilla. Los dos
puertos libres pueden ser de familias distintas. Las otras dos familias
fijan las dos coordenadas aun cuando ambas sean oblicuas. -/
namespace ReinasC2Cierre.Pares
open Finset Filter Topology ReinasCoste ReinasCoste.Diagrama
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2000

structure Par where
  i : Fam
  j : Fam
  a : Fam
  b : Fam
  ab : a ≠ b
  ai : a ≠ i
  bi : b ≠ i
  aj : a ≠ j
  bj : b ≠ j

namespace Par
variable (p : Par)

def red : Diagrama where
  q := 2
  dirs := fun k => if k = 0 then {p.a,p.b,p.i} else
    if k = 1 then {p.a,p.b,p.j} else ∅
  m := 0
  fam := fun _ => .R
  puertos := fun _ => 0
  marca := none
  par := fun v => match v with
    | .sitio 0 F => if F = p.i then .sitio 1 p.j else
        if F = p.a ∨ F = p.b then .sitio 1 F else v
    | .sitio 1 F => if F = p.j then .sitio 0 p.i else
        if F = p.a ∨ F = p.b then .sitio 0 F else v
    | _ => v
  tipo := fun v => if v = .sitio 0 p.i ∨ v = .sitio 1 p.j then .campo else .identidad

theorem puertos : p.red.Puertos =
    {.sitio 0 p.a, .sitio 0 p.b, .sitio 0 p.i,
     .sitio 1 p.a, .sitio 1 p.b, .sitio 1 p.j} := by
  have h : range 2 = ({0,1} : Finset ℕ) := by decide
  simp [Puertos,puertosSitio,puertosNudo,puertosMarca,red,h]
  ext v
  simp only [mem_insert,mem_singleton,mem_union]
  tauto

theorem casos (v : Puerto) : v ∈ p.red.Puertos ↔
    v = .sitio 0 p.a ∨ v = .sitio 0 p.b ∨ v = .sitio 0 p.i ∨
    v = .sitio 1 p.a ∨ v = .sitio 1 p.b ∨ v = .sitio 1 p.j := by
  simp only [puertos,mem_insert,mem_singleton]

theorem valido : p.red.Valido := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    change k < 2 at hk
    interval_cases k <;> simp [red,p.ab,p.ai,p.bi,p.aj,p.bj]
  · intro k hk
    change 2 ≤ k at hk
    simp [red,show k ≠ 0 by omega,show k ≠ 1 by omega]
  · intro k hk
    exact (Nat.not_lt_zero k hk).elim
  · exact fun _ _ => ⟨rfl,rfl⟩
  · intro F h
    cases h
  · intro v hv
    rcases (p.casos v).mp hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [casos,red,p.ai,p.bi,p.aj,p.bj,puertos,Puertos,puertosSitio,puertosNudo,puertosMarca,
        show range 2 = ({0,1} : Finset ℕ) by decide]
  · intro v hv
    rw [casos] at hv
    cases v with
    | sitio k F =>
      cases k
      · simp at hv
        simp [red,hv.1,hv.2.1,hv.2.2]
      · rename_i k
        cases k with
        | zero =>
          simp at hv
          simp [red,hv.1,hv.2.1,hv.2.2]
        | succ k => simp [red]
    | nudo => exact ⟨rfl,rfl⟩
    | marca => exact ⟨rfl,rfl⟩
  · intro v hv
    rcases (p.casos v).mp hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [red,p.ai,p.bi,p.aj,p.bj,famP,Puerto.esNudo]

theorem conexo : p.red.Conexo := by
  refine ⟨⟨.sitio 0 p.i,(p.casos _).mpr (by simp)⟩,?_⟩
  rintro T h ⟨v,hv,hT⟩
  have h0 := h (.sitio 0 p.i) ((p.casos _).mpr (by simp))
  have h1 := h (.sitio 1 p.j) ((p.casos _).mpr (by simp))
  simp [red,Puerto.vertice] at h0 h1
  have hi : Vertice.sitio 0 ∈ T ↔ Vertice.sitio 1 ∈ T :=
    ⟨h0,h1⟩
  have ht : Vertice.sitio 0 ∈ T := by
    rcases (p.casos v).mp hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact hT | exact hi.mpr hT
  intro w hw
  rcases (p.casos w).mp hw with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact ht | exact hi.mp ht

def z : Fin p.red.q := ⟨0,by change 0 < 2; decide⟩
def u : Fin p.red.q := ⟨1,by change 1 < 2; decide⟩

theorem rangoDos : p.red.rango = 2 := by
  have ha : p.red.Unido p.a p.z p.u := by
    simp [Unido,z,u,red,p.ai,p.aj]
  have hb : p.red.Unido p.b p.z p.u := by
    simp [Unido,z,u,red,p.bi,p.bj]
  refine rango_dos p.red p.z p.u (by simp [z,u,Fin.ext_iff]) ?_
    (rg_mismo_dos p.ab (rg_unido_mem ha) (rg_unido_mem hb))
  intro k
  have hk : k.val < 2 := k.isLt
  simp only [Fin.ext_iff,z,u]
  omega

theorem antes (F G : Fam) : (Puerto.sitio 0 F).orden < (Puerto.sitio 1 G).orden := by
  cases F <;> cases G <;> decide

theorem primero : p.red.primeros = {.sitio 0 p.a,.sitio 0 p.b,.sitio 0 p.i} := by
  ext v
  rw [primeros,mem_filter,casos]
  constructor
  · rintro ⟨hv,h⟩
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · simp
    · simp
    · simp
    · simp [red,p.aj,not_lt.mpr (antes p.a p.a).le] at h
    · simp [red,p.bj,not_lt.mpr (antes p.b p.b).le] at h
    · simp [red,not_lt.mpr (antes p.i p.j).le] at h
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl) <;> simp [red,p.ai,p.bi,antes]

theorem costeUno : p.red.coste = 1 := by
  have hk : p.red.k = 1 := by
    have he : p.red.Puertos.filter (fun v =>
        p.red.tipo v = .campo ∧ v.orden < (p.red.par v).orden) =
        p.red.primeros.filter (fun v => p.red.tipo v = .campo) := by
      ext v
      simp [primeros,and_comm,and_assoc,and_left_comm]
    rw [k,he,primero]
    simp [filter_insert,red,p.ai,p.bi]
    rw [filter_eq_self.mpr]
    · exact card_singleton _
    · simp
  have hf : p.red.f = 0 := by simp [f,red]
  rw [coste,rangoDos,hk,hf]
  simp [xb,red]

theorem misma {n : ℕ} (x y : Fin n × Fin n)
    (ha : idx p.a x.1 x.2 = idx p.a y.1 y.2)
    (hb : idx p.b x.1 x.2 = idx p.b y.1 y.2) : x = y := by
  have h := p.ab
  cases hA : p.a <;> cases hB : p.b <;>
    simp [hA,hB,idx] at ha hb h <;> apply Prod.ext <;> apply Fin.ext <;> omega

theorem incide (T : Tablero) (x y : Fin T.n × Fin T.n) :
    -delta (T.linea p.a x) (T.linea p.a y) *
      (-delta (T.linea p.b x) (T.linea p.b y)) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [delta,h]
  rw [if_neg h,neg_mul_neg]
  by_cases ha : T.linea p.a x = T.linea p.a y
  · have hb : T.linea p.b x ≠ T.linea p.b y := fun hb =>
      h (p.misma x y (congrArg Prod.snd ha) (congrArg Prod.snd hb))
    simp [delta,hb]
  simp [delta,ha]

def parFis (T : Tablero) :=
  ∑ x : Fin T.n × Fin T.n, (T.x x.1 x.2)^2 * T.d (T.linea p.i x) (T.linea p.j x)

theorem peso (T : Tablero) : valor T p.red = 1/2 * p.parFis T := by
  rw [valor_sin_nudos T _ rfl rfl (fun κ => κ.elim0)]
  have prod (pos : Fin p.red.q → Fin T.n × Fin T.n) :
      (∏ pp ∈ p.red.primeros, p.red.entrada T pos (fun κ => κ.elim0) 0 pp) =
        (if pos p.z = pos p.u then 1 else 0) *
        T.d (T.linea p.i (pos p.z)) (T.linea p.j (pos p.u)) := by
    rw [primero,prod_insert (by simp [p.ab,p.ai]),prod_insert (by simp [p.bi]),prod_singleton,
      ← p.incide,← mul_assoc]
    simp [entrada,lineaP,red,Puerto.esNudo,p.ai,p.bi,z,u,mul_assoc]
  simp_rw [prod]
  have ha := suma_doble_g T (fun x y => T.d (T.linea p.i x) (T.linea p.j y))
  unfold parFis
  rw [← ha]
  rfl

theorem plano :
    ∃ t : ℝ, ReinasExistencia.Plano (fun n : ℕ =>
      (n:ℝ)*p.parFis (tableroFis n (ReinasConjunto.tablaRaiz n))) t := by
  obtain ⟨c,K,f,hT,hf⟩ := ReinasPuente.tablasRaiz
  obtain ⟨t,ht⟩ := l4DiagramaDesde c K f ReinasConjunto.tablaRaiz hT hf p.red p.valido p.conexo
  refine ⟨2*t,?_⟩
  rw [fc_plano_iff] at ht ⊢
  have h := ht.const_mul 2
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [costeUno,peso]
  norm_num <;> ring

end Par

def tabla (n : ℕ) : Tablero := tableroFis n (ReinasConjunto.tablaRaiz n)

def contraccion (F G : Fam) (n : ℕ) : ℝ :=
  (n:ℝ) * ∑ e : Fin (tabla n).n × Fin (tabla n).n, ((tabla n).x e.1 e.2)^2 *
    (tabla n).d ((tabla n).linea F e) ((tabla n).linea G e)

theorem todos (F G : Fam) : ∃ t : ℝ, ReinasExistencia.Plano (contraccion F G) t := by
  have h : ∀ i j : Fam, ∃ a b : Fam, a ≠ b ∧ a ≠ i ∧ b ≠ i ∧ a ≠ j ∧ b ≠ j := by decide
  obtain ⟨a,b,h₁,h₂,h₃,h₄,h₅⟩ := h F G
  exact Par.plano ⟨F,G,a,b,h₁,h₂,h₃,h₄,h₅⟩

end
end ReinasC2Cierre.Pares
