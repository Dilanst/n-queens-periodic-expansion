import ReinasC2Mixtas.Doble

/-! Apéndice C, términos con tres líneas incidentes distintas.
Las copias de la segunda casilla conservan todas las identidades
salvo la de la familia reservada al enlace con la primera casilla. -/
namespace ReinasC2Mixtas.Ternas
open Finset Filter Topology ReinasCoste ReinasCoste.Diagrama
open ReinasC2Cierre.Pares (tabla Par)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 2400

def enlace (t : Tipo) (T : Tablero) (x y : Fam × ℤ) : ℝ :=
  if t = .identidad then delta x y else T.d x y

def pieza (t : Tipo) (f g h l : Fam) (T : Tablero) :=
  ∑ a : Fin T.n × Fin T.n, ∑ b : Fin T.n × Fin T.n,
    (T.x a.1 a.2 * (T.x b.1 b.2)^2) *
    (T.d (T.linea f a) (T.linea g a) * enlace t T (T.linea h a) (T.linea l b))

def contraccion (t : Tipo) (f g h l : Fam) (n : ℕ) :=
  (n:ℝ) * pieza t f g h l (tabla n)

structure Terna where
  f : Fam
  g : Fam
  h : Fam
  l : Fam
  t : Tipo
  fg : f ≠ g
  fh : f ≠ h
  gh : g ≠ h
  igual : t = .identidad → h = l

namespace Terna
variable (p : Terna)

def red : Diagrama where
  q := 3
  dirs := fun k => if k = 0 then {p.f,p.g,p.h} else if k = 1 then univ else
    if k = 2 then univ.erase p.l else ∅
  m := 0
  fam := fun _ => .R
  puertos := fun _ => 0
  marca := none
  par := fun v => match v with
    | .sitio 0 F => if F = p.f then .sitio 0 p.g else if F = p.g then .sitio 0 p.f else
        if F = p.h then .sitio 1 p.l else v
    | .sitio 1 F => if F = p.l then .sitio 0 p.h else .sitio 2 F
    | .sitio 2 F => if F = p.l then v else .sitio 1 F
    | _ => v
  tipo := fun v => if v = .sitio 0 p.f ∨ v = .sitio 0 p.g then .campo else
    if v = .sitio 0 p.h ∨ v = .sitio 1 p.l then p.t else .identidad

def z : Fin p.red.q := ⟨0,by change 0 < 3; decide⟩
def u : Fin p.red.q := ⟨1,by change 1 < 3; decide⟩
def v : Fin p.red.q := ⟨2,by change 2 < 3; decide⟩

theorem casos (w : Puerto) : w ∈ p.red.Puertos ↔
    w = .sitio 0 p.f ∨ w = .sitio 0 p.g ∨ w = .sitio 0 p.h ∨
    (∃ F, w = .sitio 1 F) ∨ (∃ F, F ≠ p.l ∧ w = .sitio 2 F) := by
  have h : range 3 = ({0,1,2} : Finset ℕ) := by decide
  simp [Puertos,puertosSitio,puertosNudo,puertosMarca,red,h,mem_image,
    eq_comm (a:=w),or_left_comm,or_assoc,or_comm]

theorem valido : p.red.Valido := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro k hk
    change k < 3 at hk
    have hc : Fintype.card Fam = 4 := by decide
    interval_cases k <;>
      simp [red,p.fg,p.fh,p.gh,card_erase_of_mem,mem_univ,hc]
  · intro k hk
    change 3 ≤ k at hk
    simp [red,show k ≠ 0 by omega,show k ≠ 1 by omega,show k ≠ 2 by omega]
  · intro k hk
    exact (Nat.not_lt_zero k hk).elim
  · exact fun _ _ => ⟨rfl,rfl⟩
  · intro _ h
    cases h
  · intro w hw
    rw [casos]
    rcases (p.casos w).mp hw with rfl|rfl|rfl|⟨F,rfl⟩|⟨F,hF,rfl⟩
    · simp [red,p.fg,p.fg.symm]
    · simp [red,p.fg,p.fg.symm]
    · simp [red,p.fh.symm,p.gh.symm]
    · by_cases hF : F = p.l
      · simp [red,hF,p.fh.symm,p.gh.symm]
      · simp [red,hF]
    · simp [red,hF]
  · intro w hw
    rw [casos] at hw
    cases w with
    | sitio k F =>
      by_cases h₀ : k = 0
      · subst k
        simp at hw
        simp [red,hw.1,hw.2.1,hw.2.2]
      by_cases h₁ : k = 1
      · subst k
        simp at hw
      by_cases h₂ : k = 2
      · subst k
        simp at hw
        simp [red,hw]
      match k with
      | 0 => contradiction
      | 1 => contradiction
      | 2 => contradiction
      | _+3 => simp [red]
    | nudo => exact ⟨rfl,rfl⟩
    | marca => exact ⟨rfl,rfl⟩
  · intro w hw
    rcases (p.casos w).mp hw with rfl|rfl|rfl|⟨F,rfl⟩|⟨F,hF,rfl⟩
    · simp [red]
    · simp [red]
    · simp [red,p.fh.symm,p.gh.symm,famP,Puerto.esNudo]
      exact fun ht => (p.igual ht).symm
    · by_cases hF : F = p.l
      · simp [red,hF,famP,Puerto.esNudo]
        exact p.igual
      · simp [red,hF,famP,Puerto.esNudo]
    · simp [red,hF,famP,Puerto.esNudo]

theorem conexo : p.red.Conexo := by
  refine ⟨⟨.sitio 0 p.h,(p.casos _).mpr (by simp)⟩,?_⟩
  rintro S hs ⟨w,hw,hS⟩
  obtain ⟨F,hF⟩ : ∃ F, F ≠ p.l := by cases p.l <;> decide
  have e₀ := hs (.sitio 0 p.h) ((p.casos _).mpr (by simp))
  have e₁ := hs (.sitio 1 p.l) ((p.casos _).mpr (by simp))
  have e₂ := hs (.sitio 1 F) ((p.casos _).mpr (by simp))
  have e₃ := hs (.sitio 2 F) ((p.casos _).mpr (by simp [hF]))
  simp [Puerto.vertice,red,p.fh.symm,p.gh.symm,hF] at e₀ e₁ e₂ e₃
  have h₁ : Vertice.sitio 1 ∈ S := by
    rcases (p.casos w).mp hw with rfl|rfl|rfl|⟨_,rfl⟩|⟨_,_,rfl⟩ <;>
      first | exact e₀ hS | exact hS | exact e₃ hS
  intro y hy
  rcases (p.casos y).mp hy with rfl|rfl|rfl|⟨_,rfl⟩|⟨_,_,rfl⟩ <;>
    first | exact e₁ h₁ | exact h₁ | exact e₂ h₁


def inicial : Fam :=
  if (Puerto.sitio 0 p.f).orden < (Puerto.sitio 0 p.g).orden then p.f else p.g

theorem distinto : p.inicial ≠ p.h := by
  unfold inicial
  split
  · exact p.fh
  · exact p.gh

theorem orden : (Puerto.sitio 0 p.f).orden ≠ (Puerto.sitio 0 p.g).orden := by
  have h : ∀ F G : Fam, F ≠ G → (Puerto.sitio 0 F).orden ≠ (Puerto.sitio 0 G).orden :=
    by decide
  exact h _ _ p.fg

theorem antesDos (F : Fam) : (Puerto.sitio 1 F).orden < (Puerto.sitio 2 F).orden := by
  cases F <;> decide

def copias (l : Fam) := (univ.erase l).image (Puerto.sitio 1)

theorem primero : p.red.primeros =
    insert (.sitio 0 p.inicial) (insert (.sitio 0 p.h) (copias p.l)) := by
  ext w
  rw [primeros,mem_filter,casos]
  constructor
  · rintro ⟨hw,ho⟩
    rcases hw with rfl|rfl|rfl|⟨F,rfl⟩|⟨F,hF,rfl⟩
    · simp [red] at ho
      simp [inicial,ho]
    · simp [red,p.fg.symm] at ho
      simp [inicial,not_lt.mpr ho.le]
    · simp
    · by_cases hF : F = p.l
      · subst F
        simp [red,not_lt.mpr (Par.antes p.h p.l).le] at ho
      · simp [copias,hF]
    · simp [red,hF,not_lt.mpr (antesDos F).le] at ho
  · simp only [mem_insert,copias,mem_image,mem_erase,mem_univ,and_true]
    rintro (rfl|rfl|⟨F,hF,rfl⟩)
    · unfold inicial
      split
      next h => simp [red,h]
      next h => simp [red,p.fg.symm,lt_of_le_of_ne (le_of_not_gt h) p.orden.symm]
    · simp [red,p.fh.symm,p.gh.symm,Par.antes]
    · simp [red,hF,antesDos]

theorem costeUno (hr : p.red.rango = if p.t = .identidad then 3 else 2) :
    p.red.coste = 1 := by
  have he : p.red.Puertos.filter (fun w =>
      p.red.tipo w = .campo ∧ w.orden < (p.red.par w).orden) =
      p.red.primeros.filter (fun w => p.red.tipo w = .campo) := by
    ext w
    simp [primeros,and_comm,and_assoc,and_left_comm]
  have h₀ : p.red.tipo (.sitio 0 p.inicial) = .campo := by
    unfold inicial
    split <;> simp [red]
  have h₁ : p.red.tipo (.sitio 0 p.h) = p.t := by simp [red,p.fh.symm,p.gh.symm]
  have h₂ : (copias p.l).filter (fun w => p.red.tipo w = .campo) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro w hw
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hw
    simp [red,(mem_erase.mp hF).1]
  have hk : p.red.k = if p.t = .identidad then 1 else 2 := by
    rw [k,he,primero,filter_insert,filter_insert,h₀,h₁,h₂]
    cases ht : p.t <;> simp [p.distinto]
  have hf : p.red.f = 0 := by simp [Diagrama.f,red]
  rw [coste,hr,hk,hf]
  cases ht : p.t <;> simp [red,xb]

theorem simetria (n : ℕ) (x y : Fam × ℤ) : (tabla n).d x y = (tabla n).d y x := by
  let a := fun i j => ReinasConjunto.tablaRaiz n i j / (n:ℝ)
  let M := matE n + 1 - (1 + matH n a)⁻¹
  have hE : (matE n)ᵀ = matE n := by
    ext i j
    simp only [Matrix.transpose_apply,matE,Matrix.of_apply,proyFis,mul_comm]
  have hM : Mᵀ = M := by
    unfold M
    rw [Matrix.transpose_sub,Matrix.transpose_nonsing_inv,Matrix.transpose_add,
      Matrix.transpose_add,hE,Matrix.transpose_one,fa_matH_simetrica]
  change nucleoDe M x y = nucleoDe M y x
  by_cases h : x ∈ todasFis n ∧ y ∈ todasFis n
  · rw [nucleoDe,nucleoDe,dif_pos h,dif_pos h.symm]
    exact (congrArg (fun A : Matrix (LinFis n) (LinFis n) ℝ =>
      A ⟨x,h.1⟩ ⟨y,h.2⟩) hM).symm
  · rw [nucleoDe,nucleoDe,dif_neg h,dif_neg (mt And.symm h)]


def signo (t : Tipo) : ℝ := if t = .identidad then 1 else -1

theorem producto (T : Tablero) (hs : ∀ x y, T.d x y = T.d y x)
    (pos : Fin p.red.q → Fin T.n × Fin T.n) :
    (∏ pp ∈ p.red.primeros, p.red.entrada T pos (fun κ => κ.elim0) 0 pp) =
      (if pos p.u = pos p.v then 1 else 0) * (signo p.t *
        (T.d (T.linea p.f (pos p.z)) (T.linea p.g (pos p.z)) *
          enlace p.t T (T.linea p.h (pos p.z)) (T.linea p.l (pos p.u)))) := by
  let e := p.red.entrada T pos (fun κ => κ.elim0) 0
  have h₀ : e (.sitio 0 p.inicial) =
      T.d (T.linea p.f (pos p.z)) (T.linea p.g (pos p.z)) := by
    unfold inicial
    split
    · simp [e,entrada,lineaP,red,Puerto.esNudo,z]
    · rw [hs (T.linea p.f (pos p.z))]
      simp [e,entrada,lineaP,red,Puerto.esNudo,z,p.fg.symm]
  have h₁ : e (.sitio 0 p.h) =
      -signo p.t * enlace p.t T (T.linea p.h (pos p.z)) (T.linea p.l (pos p.u)) := by
    cases ht : p.t <;>
      simp [e,entrada,lineaP,red,Puerto.esNudo,z,u,p.fh.symm,p.gh.symm,ht,enlace,signo]
  have h₂ : (∏ w ∈ copias p.l, e w) = -(if pos p.u = pos p.v then 1 else 0) := by
    rw [copias,prod_image (fun F _ G _ h => by cases h; rfl),← ReinasC2Mixtas.Doble.producto p.l T]
    refine prod_congr rfl fun F hF => ?_
    simp [e,entrada,lineaP,red,Puerto.esNudo,u,v,(mem_erase.mp hF).1]
  change (∏ pp ∈ p.red.primeros, e pp) = _
  rw [primero,prod_insert (by simp [copias,p.distinto]),prod_insert (by simp [copias]),
    h₀,h₁,h₂]
  split <;> ring

theorem sumaTres (T : Tablero) (g : Fin T.n × Fin T.n → Fin T.n × Fin T.n → ℝ) :
    (∑ pos : Fin 3 → Fin T.n × Fin T.n,
      (∏ i, T.x (pos i).1 (pos i).2) * ((if pos 1 = pos 2 then 1 else 0) *
        g (pos 0) (pos 1))) =
      ∑ a : Fin T.n × Fin T.n, ∑ b : Fin T.n × Fin T.n,
        (T.x a.1 a.2 * (T.x b.1 b.2)^2) * g a b := by
  let A := Fin T.n × Fin T.n
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (2+1) => A)),Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have h : (∑ b : Fin T.n × Fin T.n, (T.x a.1 a.2 * (T.x b.1 b.2)^2) * g a b) =
      T.x a.1 a.2 * ∑ b : Fin T.n × Fin T.n, (T.x b.1 b.2)^2 * (fun x _ => g a x) b b := by
    simp only [mul_sum,mul_assoc]
  rw [h,← suma_doble_g T (fun x _ => g a x),mul_sum]
  refine sum_congr rfl fun pos _ => ?_
  simp [Fin.consEquiv,Fin.prod_univ_succ,mul_assoc]
  rfl

theorem peso (T : Tablero) (hs : ∀ x y, T.d x y = T.d y x) :
    valor T p.red = signo p.t / 6 * pieza p.t p.f p.g p.h p.l T := by
  rw [valor_sin_nudos T _ rfl rfl (fun κ => κ.elim0)]
  simp_rw [p.producto T hs]
  have h := sumaTres T (fun a b => signo p.t *
    (T.d (T.linea p.f a) (T.linea p.g a) * enlace p.t T (T.linea p.h a) (T.linea p.l b)))
  change 1 / (↑(Nat.factorial 3) : ℝ) * _ = _
  rw [show (↑(Nat.factorial 3) : ℝ) = 6 by norm_num [Nat.factorial]]
  unfold pieza
  refine (congrArg (fun a : ℝ => (1:ℝ)/6 * a) h).trans ?_
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem plano (hr : p.red.rango = if p.t = .identidad then 3 else 2) :
    ∃ c : ℝ, ReinasExistencia.Plano (contraccion p.t p.f p.g p.h p.l) c := by
  obtain ⟨c,K,f,hT,hf⟩ := ReinasPuente.tablasRaiz
  obtain ⟨a,ha⟩ := l4DiagramaDesde c K f ReinasConjunto.tablaRaiz hT hf p.red p.valido p.conexo
  refine ⟨6 * signo p.t * a,?_⟩
  rw [fc_plano_iff] at ha ⊢
  have h := ha.const_mul (6 * signo p.t)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [p.costeUno hr]
  have he : valor (tableroFis n (ReinasConjunto.tablaRaiz n)) p.red =
      signo p.t / 6 * pieza p.t p.f p.g p.h p.l (tabla n) := p.peso _ (simetria n)
  rw [he,contraccion]
  have hx : signo p.t ^ 2 = 1 := by cases ht : p.t <;> norm_num [signo]
  norm_num
  linear_combination (n:ℝ)^2 * pieza p.t p.f p.g p.h p.l (tabla n) * hx

end Terna
end
end ReinasC2Mixtas.Ternas

