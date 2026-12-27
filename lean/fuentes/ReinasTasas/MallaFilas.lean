import ReinasTasas.MallaJet
namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

variable {n : ℕ}


def Tangente (y : VectorR n) : Prop :=
  ∀ i, (∑ a ∈ univ.filter (fun a => i ∈ inc n (raiz n) a), y a) = 0

theorem parNulo {y : VectorR n} (hy : Tangente y) (w : Fin (raiz n).card → ℝ) :
    ∑ a, y a * ReinasMascara.lectura (inc n (raiz n)) w a = 0 := by
  rw [ReinasMascara.parMargen (J := univ) (fun _ _ => subset_univ _)]
  exact sum_eq_zero (fun i _ => by rw [ReinasMascara.margen,hy i,zero_mul])

/-- Unicidad de la proyección en la métrica diagonal 1/q. -/
theorem determinaP {q v x : VectorR n} {P : VectorR n →L[ℝ] VectorR n}
    (hq : ∀ a, 0 < q a) (hp : EsProyector n q P) (hv : Tangente v)
    (he : ∀ y : VectorR n, Tangente y → ∑ a, y a * ((v a - x a)/q a) = 0) :
    v = P x := by
  obtain ⟨hz,w,hw⟩ := hp x
  let y : VectorR n := fun a => v a - P x a
  have hy : Tangente y := by
    intro i
    unfold y
    rw [sum_sub_distrib,hv i,hz i,sub_zero]
  have e : ∑ a, (y a)^2 / q a = 0 := by
    have heq := congrArg₂ (· + ·) (he y hy) (parNulo hy w)
    simp only [add_zero,← sum_add_distrib] at heq
    rw [← heq]
    apply sum_congr rfl
    intro a _
    have heq : ReinasMascara.lectura (inc n (raiz n)) w a = (x a - P x a)/q a := by
      rw [hw,mul_div_cancel_left₀ _ (hq a).ne']
    rw [heq]
    unfold y
    ring
  have hn : ∀ a ∈ (univ : Finset (Ind n (raiz n))), 0 ≤ y a ^ 2 / q a :=
    fun a _ => div_nonneg (sq_nonneg _) (hq a).le
  funext a
  have h := (sum_eq_zero_iff_of_nonneg hn).mp e a (mem_univ _)
  have h' := (div_eq_zero_iff.mp h).resolve_right (hq a).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h')

def masaJet (k n : ℕ) : VectorR n := fun a => dM k (fun t => familiaRaiz n t a)

theorem puntoCerca (hn : 128 ≤ n) :
    ∀ᶠ t : ℝ in 𝓝 0, EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t) := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) ReinasMomentos.analiticaP.1] with t ht
  exact (existeEscalaDisco hn t (by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le)).1

theorem masaTangente (hn : 128 ≤ n) (k : ℕ) : Tangente (masaJet (k+1) n) := by
  intro i
  let S := univ.filter (fun a => i ∈ inc n (raiz n) a)
  have he : (fun t => ∑ a ∈ S, familiaRaiz n t a) =ᶠ[𝓝 (0:ℝ)] fun _ => (1:ℝ) := by
    filter_upwards [puntoCerca hn] with t ht
    exact ht.eq i (mem_univ _)
  have h := dMc (k+1) he
  rw [dMsum S _ _ (fisAnalitica hn),dMs k (fun _ => 1)] at h
  have hz := dMmul k 0 (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) 0)
  rw [deriv_const',show dM k (fun _ => 0) = 0 by simpa using hz] at h
  exact h

def lecturaM (n : ℕ) (a : Ind n (raiz n)) (t : ℝ) :=
  Real.log (familiaRaiz n t a) +
    (if (inc n (raiz n) a).card = 4 then 3 * Real.log (1-(n:ℝ)*t*familiaRaiz n t a) else 0)

theorem ortogonalM (hn : 128 ≤ n) (k : ℕ) {y : VectorR n} (hy : Tangente y) :
    ∑ a, y a * dM (k+1) (lecturaM n a) = 0 := by
  have ha (a : Ind n (raiz n)) : AnalyticAt ℝ (lecturaM n a) 0 := by
    have h := (fisAnalitica hn a).log ((perfilOrigen hn).pos a)
    have he : AnalyticAt ℝ (fun t => 1-(n:ℝ)*t*familiaRaiz n t a) 0 :=
      analyticAt_const.fun_sub (analiticaT hn a)
    unfold lecturaM
    split_ifs
    · exact h.fun_add (analyticAt_const.fun_mul (he.log (by simp)))
    · exact h.fun_add analyticAt_const
  let F := fun a t => y a * lecturaM n a t
  have he : (fun t => ∑ a, F a t) =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [puntoCerca hn] with t ht
    obtain ⟨w,hw⟩ := potencialEnT ht
    rw [← parNulo hy (fun i => w i - 1)]
    refine sum_congr rfl (fun a _ => ?_)
    have hv : ReinasMascara.lectura (inc n (raiz n)) (fun i => w i - 1) a =
        ReinasMascara.lectura (inc n (raiz n)) w a - ((inc n (raiz n) a).card : ℝ) := by
      simp [ReinasMascara.lectura,sum_sub_distrib]
    rw [hv,← hw]
    unfold F lecturaM
    ring
  have hf (a : Ind n (raiz n)) : AnalyticAt ℝ (F a) 0 := analyticAt_const.fun_mul (ha a)
  have h := dMc (k+1) he
  rw [dMsum univ F _ hf] at h
  have hz := dMmul (k+1) 0 (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) 0)
  rw [← show dM (k+1) (fun _ => 0) = 0 by simpa using hz,← h]
  exact sum_congr rfl fun a _ => (dMmul (k+1) (y a) (ha a)).symm

theorem dosLogM {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) (hp : 0 < f 0) :
    dM 1 (fun t => Real.log (f t)) = dM 1 f / f 0 ∧
    dM 2 (fun t => Real.log (f t)) = dM 2 f / f 0 - (dM 1 f / f 0)^2 := by
  have hl : dM 1 (fun t => Real.log (f t)) = dM 1 f / f 0 := by
    simp only [dMs 0,dM0]
    exact (h.differentiableAt.hasDerivAt.log hp.ne').deriv
  refine ⟨hl,?_⟩
  have he : (fun t => f t * deriv (fun s => Real.log (f s)) t) =ᶠ[𝓝 (0:ℝ)] deriv f := by
    filter_upwards [h.eventually_analyticAt,h.continuousAt.eventually_ne hp.ne'] with t ht hn
    rw [(ht.differentiableAt.hasDerivAt.log hn).deriv,mul_div_cancel₀ _ hn]
  have hd := dMc 1 he
  rw [dMp1 h (h.log hp).deriv,← dMs 1,← dMs 1] at hd
  simp only [dMs 0,dM0] at hl
  rw [hl] at hd
  simp only [dMs 0,dM0] at hd ⊢
  field_simp at hd ⊢
  norm_num at hd
  linear_combination (f 0) * hd

def fuenteUno (n : ℕ) : VectorR n := fun a =>
  if (inc n (raiz n) a).card = 4 then 3*(n:ℝ)*(familiaRaiz n 0 a)^2 else 0

def fuenteDos (n : ℕ) (v : VectorR n) : VectorR n := fun a =>
  (v a)^2 / familiaRaiz n 0 a +
  (if (inc n (raiz n) a).card = 4 then
     3*familiaRaiz n 0 a * (2*(n:ℝ)*v a + ((n:ℝ)*familiaRaiz n 0 a)^2) else 0)

theorem derivLectura (hn : 128 ≤ n) (a : Ind n (raiz n)) :
    dM 1 (lecturaM n a) = (masaJet 1 n a - fuenteUno n a)/familiaRaiz n 0 a ∧
    dM 2 (lecturaM n a) = (masaJet 2 n a - fuenteDos n (masaJet 1 n) a)/familiaRaiz n 0 a := by
  let q := fun t => familiaRaiz n t a
  let g := fun t => 1-(n:ℝ)*t*q t
  have hq : AnalyticAt ℝ q 0 := fisAnalitica hn a
  have hp : 0 < q 0 := (perfilOrigen hn).pos a
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.fun_sub (analiticaT hn a)
  have hg0 : g 0 = 1 := by simp [g]
  obtain ⟨hq1,hq2⟩ := dosLogM hq hp
  obtain ⟨hg1,hg2⟩ := dosLogM hg (by rw [hg0]; norm_num)
  have h₁ : dM 1 g = -(n:ℝ)*q 0 := by
    simp only [dMs 0,dM0]
    have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul (n:ℝ)).mul
      hq.differentiableAt.hasDerivAt).const_sub 1).deriv
    simpa [g] using hd
  have h₂ : dM 2 g = -2*(n:ℝ)*dM 1 q := by
    have he : g = fun t => 1 - (n:ℝ)*(t*q t) := by funext t; simp [g,mul_assoc]
    have hi : AnalyticAt ℝ (fun t => t*q t) 0 := analyticAt_id.fun_mul hq
    have ha : AnalyticAt ℝ (fun t => (n:ℝ)*(t*q t)) 0 := analyticAt_const.fun_mul hi
    have hz : dM 2 (fun _ => 1) = 0 := by
      rw [dMs 1,deriv_const',dMs 0,deriv_const',dM0]
    rw [he,dMsub 2 (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) 0) ha,hz,dMmul _ _ hi,dMt 1 hq]
    norm_num
    ring
  have ha : AnalyticAt ℝ (fun t => 3 * Real.log (g t)) 0 :=
    analyticAt_const.fun_mul (hg.log (by rw [hg0]; norm_num))
  by_cases h : (inc n (raiz n) a).card = 4
  · have he : lecturaM n a = fun t => Real.log (q t) + 3 * Real.log (g t) := by
      funext t
      simp [lecturaM,h,g,q]
    have hl := hg.log (show 0 < g 0 by rw [hg0]; norm_num)
    simp only [fuenteUno,fuenteDos,masaJet,h,if_true,he]
    rw [dMadd 1 (hq.log hp) ha,dMadd 2 (hq.log hp) ha,dMmul 1 3 hl,dMmul 2 3 hl,
      hq1,hq2,hg1,hg2,h₁,h₂,hg0]
    change _ = (dM 1 q - 3*(n:ℝ)*(q 0)^2)/q 0 ∧
      _ = (dM 2 q - ((dM 1 q)^2/q 0 + 3*q 0*(2*(n:ℝ)*dM 1 q + ((n:ℝ)*q 0)^2)))/q 0
    constructor <;> field_simp <;> ring
  · have he : lecturaM n a = fun t => Real.log (q t) := by
      funext t
      simp [lecturaM,h,q]
    simp only [fuenteUno,fuenteDos,masaJet,h,if_false,he,sub_zero,add_zero,hq1,hq2]
    refine ⟨rfl,?_⟩
    change _ = (dM 2 q - (dM 1 q)^2/q 0)/q 0
    ring

/-- Las dos derivadas de la rama se obtienen con el mismo proyector
de Poisson y dos fuentes explícitas. En la segunda se conservan las
vacancias, pues la curvatura de log q actúa sobre todos los átomos. -/
theorem dosProyecciones (hn : 128 ≤ n) {P : VectorR n →L[ℝ] VectorR n}
    (hp : EsProyector n (familiaRaiz n 0) P) :
    masaJet 1 n = P (fuenteUno n) ∧
    masaJet 2 n = P (fuenteDos n (P (fuenteUno n))) := by
  have h₁ : masaJet 1 n = P (fuenteUno n) := by
    apply determinaP (perfilOrigen hn).pos hp (masaTangente hn 0)
    intro y hy
    refine Eq.trans ?_ (ortogonalM hn 0 hy)
    exact sum_congr rfl (fun a _ => by rw [(derivLectura hn a).1])
  refine ⟨h₁,?_⟩
  rw [← h₁]
  apply determinaP (perfilOrigen hn).pos hp (masaTangente hn 1)
  intro y hy
  refine Eq.trans ?_ (ortogonalM hn 1 hy)
  exact sum_congr rfl (fun a _ => by rw [(derivLectura hn a).2])

theorem proyeccionesFisicas :
    ∀ᶠ n : ℕ in atTop, ∃ P, EsProyector n (familiaRaiz n 0) P ∧
      masaJet 1 n = P (fuenteUno n) ∧ masaJet 2 n = P (fuenteDos n (P (fuenteUno n))) := by
  filter_upwards [eventually_ge_atTop 128,detFisPos] with n hn hd
  obtain ⟨P,hp⟩ := proyectorRaiz (by omega) (perfilOrigen hn) hd rfl
  exact ⟨P,hp,dosProyecciones hn hp⟩

theorem mediaPorProyector (hn : 128 ≤ n) {P : VectorR n →L[ℝ] VectorR n}
    (hp : EsProyector n (familiaRaiz n 0) P) (F : ℝ → ℝ → ℝ → ℝ) :
    mediaM F n =
      (∑ a ∈ interiorT n, F ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*P (fuenteUno n) a)
        ((n:ℝ)*P (fuenteDos n (P (fuenteUno n))) a)) / (n:ℝ)^2 := by
  obtain ⟨h₁,h₂⟩ := dosProyecciones hn hp
  have h (a : Ind n (raiz n)) (k : ℕ) :
      dM k (perfM n a) = (n:ℝ)*masaJet k n a := dMmul _ _ (fisAnalitica hn a)
  unfold mediaM
  congr 1
  refine sum_congr rfl (fun a _ => ?_)
  rw [h a 1,h a 2,h₁,h₂]
  rfl

end
end ReinasTasas

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

variable {n : ℕ}


/-- Valor, primera y segunda derivadas (sin factorial). -/
structure Trio where
  base : ℝ
  uno : ℝ
  dos : ℝ

def datoT (f : ℝ → ℝ) : Trio := ⟨f 0,dM 1 f,dM 2 f⟩
def Trio.prod (a b : Trio) : Trio :=
  ⟨a.base*b.base,a.uno*b.base+a.base*b.uno,
    a.dos*b.base+2*a.uno*b.uno+a.base*b.dos⟩

def listaT {α : Type} (f : α → Trio) (s : List α) : Trio :=
  s.foldr (fun i a => (f i).prod a) ⟨1,0,0⟩

theorem datoProducto {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    datoT (fun t => f t*g t) = (datoT f).prod (datoT g) := by
  unfold datoT Trio.prod
  rw [dMp1 hf hg,dMp2 hf hg]

theorem datoLista {α : Type} (s : List α) (f : α → ℝ → ℝ)
    (h : ∀ i, AnalyticAt ℝ (f i) 0) :
    AnalyticAt ℝ (fun t => (s.map (fun i => f i t)).prod) 0 ∧
    datoT (fun t => (s.map (fun i => f i t)).prod) = listaT (fun i => datoT (f i)) s := by
  induction s with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    refine ⟨analyticAt_const,?_⟩
    simp only [datoT,listaT,List.foldr_nil,dMs 1,dMs 0,dM0,deriv_const']
  | cons i s ih =>
    simp only [List.map_cons,List.prod_cons]
    refine ⟨(h i).fun_mul ih.1,?_⟩
    rw [datoProducto (h i) ih.1,ih.2]
    rfl

theorem datoFinito {α : Type} (s : Finset α) (f : α → ℝ → ℝ)
    (h : ∀ i, AnalyticAt ℝ (f i) 0) :
    datoT (fun t => ∏ i ∈ s, f i t) = listaT (fun i => datoT (f i)) s.toList := by
  simpa only [prod_map_toList] using (datoLista s.toList f h).2

def determinanteT {r : ℕ} (B : Fin r → Fin r → Trio) : Trio :=
  let fila := fun σ : Equiv.Perm (Fin r) =>
    listaT (fun i => B (σ i) i) (univ : Finset (Fin r)).toList
  let peso := fun σ : Equiv.Perm (Fin r) => ((Equiv.Perm.sign σ : ℤ):ℝ)
  ⟨∑ σ, peso σ * (fila σ).base, ∑ σ, peso σ * (fila σ).uno, ∑ σ, peso σ * (fila σ).dos⟩

/-- La evaluación mediante Leibniz no requiere divisiones por entradas
de la matriz. En particular vale cuando hay intersecciones vacías. -/
theorem datoDet {r : ℕ} (M : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (h : ∀ i j, AnalyticAt ℝ (fun t => M t i j) 0) :
    datoT (fun t => (M t).det) = determinanteT (fun i j => datoT (fun t => M t i j)) := by
  let p := fun (σ : Equiv.Perm (Fin r)) (t : ℝ) => ∏ i, M t (σ i) i
  let w := fun σ : Equiv.Perm (Fin r) => ((Equiv.Perm.sign σ : ℤ):ℝ)
  have ha (σ : Equiv.Perm (Fin r)) : AnalyticAt ℝ (p σ) 0 :=
    Finset.analyticAt_prod (f:=fun i t => M t (σ i) i) univ (fun i _ => h _ _)
  have hb (σ : Equiv.Perm (Fin r)) : AnalyticAt ℝ (fun t => w σ * p σ t) 0 :=
    analyticAt_const.fun_mul (ha σ)
  have hc (σ : Equiv.Perm (Fin r)) :
      listaT (fun i => datoT (fun t => M t (σ i) i)) (univ : Finset (Fin r)).toList =
      datoT (p σ) :=
    (datoFinito univ (fun i t => M t (σ i) i) (fun i => h _ _)).symm
  have he : (fun t => (M t).det) = fun t => ∑ σ, w σ * p σ t :=
    funext fun t => Matrix.det_apply' (M t)
  have hd (k : ℕ) : dM k (fun t => ∑ σ, w σ * p σ t) = ∑ σ, w σ * dM k (p σ) := by
    rw [dMsum univ _ k hb]
    exact sum_congr rfl (fun σ _ => dMmul _ _ (ha σ))
  rw [he]
  unfold determinanteT
  simp only [hc]
  unfold datoT
  rw [hd,hd]

end
end ReinasTasas

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3600000

variable {n : ℕ}


/-- El exceso de respuesta satisface la ecuación
 e = t (3 r q² + 4 r q e) con r = n en las casillas y r = 0 en las vacancias. -/
def excesoM (r : ℝ) (q : ℝ → ℝ) (t : ℝ) :=
  q t * (1-r*t*q t)/(1-4*(r*t)*q t) - q t

def eUno (r x : ℝ) := 3*r*x^2
def eDos (r x v : ℝ) := 2*(6*r*x*v + 4*r*x*eUno r x)
def eTres (r x v w : ℝ) :=
  3*(6*r*(x*w + v^2) + 4*r*(x*eDos r x v + 2*v*eUno r x))

theorem analiticaExceso {q : ℝ → ℝ} (h : AnalyticAt ℝ q 0) (r : ℝ) :
    AnalyticAt ℝ (excesoM r q) 0 := by
  have hi : AnalyticAt ℝ (fun t : ℝ => r*t) 0 := analyticAt_const.fun_mul analyticAt_id
  have ha : AnalyticAt ℝ (fun t => 1-r*t*q t) 0 := analyticAt_const.fun_sub (hi.fun_mul h)
  have hb : AnalyticAt ℝ (fun t => 1-4*(r*t)*q t) 0 :=
    analyticAt_const.fun_sub ((analyticAt_const.fun_mul hi).fun_mul h)
  exact ((h.fun_mul ha).fun_div hb (by simp)).fun_sub h

theorem derivExceso {q : ℝ → ℝ} (h : AnalyticAt ℝ q 0) (r : ℝ) :
    dM 1 (excesoM r q) = eUno r (q 0) ∧
    dM 2 (excesoM r q) = eDos r (q 0) (dM 1 q) ∧
    dM 3 (excesoM r q) = eTres r (q 0) (dM 1 q) (dM 2 q) := by
  let e := excesoM r q
  have he : AnalyticAt ℝ e 0 := analiticaExceso h r
  have he0 : e 0 = 0 := by simp [e,excesoM]
  let f := fun t => 3*r*(q t*q t) + 4*r*(q t*e t)
  have ha : AnalyticAt ℝ (fun t => 3*r*(q t*q t)) 0 := analyticAt_const.fun_mul (h.fun_mul h)
  have hb : AnalyticAt ℝ (fun t => 4*r*(q t*e t)) 0 := analyticAt_const.fun_mul (h.fun_mul he)
  have hf : AnalyticAt ℝ f 0 := ha.fun_add hb
  have hx : e =ᶠ[𝓝 (0:ℝ)] fun t => t*f t := by
    have hi : AnalyticAt ℝ (fun t : ℝ => r*t) 0 := analyticAt_const.fun_mul analyticAt_id
    have hd : AnalyticAt ℝ (fun t => 1-4*(r*t)*q t) 0 :=
      analyticAt_const.fun_sub ((analyticAt_const.fun_mul hi).fun_mul h)
    have hv : ∀ᶠ t : ℝ in 𝓝 0, 1-4*(r*t)*q t ≠ 0 := hd.continuousAt.eventually_ne (by simp)
    filter_upwards [hv] with t ht
    unfold f e excesoM
    field_simp
    ring
  have hd (k : ℕ) : dM (k+1) e = ((k:ℝ)+1) *
      (3*r*dM k (fun t => q t*q t) + 4*r*dM k (fun t => q t*e t)) := by
    rw [dMc _ hx,dMt k hf]
    unfold f
    rw [dMadd _ ha hb,dMmul _ _ (h.fun_mul h),dMmul _ _ (h.fun_mul he)]
  have h₁ : dM 1 e = eUno r (q 0) := by
    rw [hd 0,dM0,dM0,he0]
    unfold eUno
    push_cast
    ring
  have h₂ : dM 2 e = eDos r (q 0) (dM 1 q) := by
    rw [hd 1,dMp1 h h,dMp1 h he,he0,h₁]
    unfold eDos
    push_cast
    ring
  refine ⟨h₁,h₂,?_⟩
  change dM 3 e = _
  rw [hd 2,dMp2 h h,dMp2 h he,he0,h₁,h₂]
  unfold eTres
  push_cast
  ring

def factorM (n : ℕ) (a : Ind n (raiz n)) : ℝ :=
  if (inc n (raiz n) a).card = 4 then (n:ℝ) else 0

def ramaM (n : ℕ) (a : Ind n (raiz n)) (t : ℝ) := familiaRaiz n t a

def incrementoM (n : ℕ) (a : Ind n (raiz n)) := excesoM (factorM n a) (ramaM n a)

theorem respuestaM (a : Ind n (raiz n)) :
    (fun t => respuestaEscala n t a) = fun t => ramaM n a t + incrementoM n a t := by
  funext t
  simp [respuestaEscala,ramaM,incrementoM,excesoM,factorM]
  split_ifs <;> simp

theorem analiticaRespuesta (hn : 128 ≤ n) (a : Ind n (raiz n)) :
    AnalyticAt ℝ (fun t => respuestaEscala n t a) 0 := by
  rw [respuestaM]
  exact (fisAnalitica hn a).fun_add (analiticaExceso (fisAnalitica hn a) _)

def aporte1 (n : ℕ) : VectorR n := fun a =>
  eUno (factorM n a) (familiaRaiz n 0 a)
def aporte2 (v : VectorR n) : VectorR n := fun a =>
  eDos (factorM n a) (familiaRaiz n 0 a) (v a)
def aporte3 (v w : VectorR n) : VectorR n := fun a =>
  eTres (factorM n a) (familiaRaiz n 0 a) (v a) (w a)

theorem datosExceso (hn : 128 ≤ n) (a : Ind n (raiz n)) :
    dM 1 (incrementoM n a) = aporte1 n a ∧
    dM 2 (incrementoM n a) = aporte2 (n:=n) (masaJet 1 n) a ∧
    dM 3 (incrementoM n a) = aporte3 (n:=n) (masaJet 1 n) (masaJet 2 n) a :=
  derivExceso (fisAnalitica hn a) (factorM n a)

theorem datosRespuesta (hn : 128 ≤ n) (a : Ind n (raiz n)) :
    dM 1 (fun t => respuestaEscala n t a) = (masaJet 1 n + aporte1 n) a ∧
    dM 2 (fun t => respuestaEscala n t a) =
      (masaJet 2 n + aporte2 (n:=n) (masaJet 1 n)) a := by
  have hr : AnalyticAt ℝ (ramaM n a) 0 := fisAnalitica hn a
  have he : AnalyticAt ℝ (incrementoM n a) 0 := analiticaExceso hr _
  rw [respuestaM,dMadd 1 hr he,dMadd 2 hr he,(datosExceso hn a).1,(datosExceso hn a).2.1]
  exact ⟨rfl,rfl⟩

def matrizR (n : ℕ) (t : ℝ) : Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℝ :=
  Matrix.of fun i j => corregida (inc n (raiz n)) (respuestaEscala n t) (polar n (raiz n)) i j

def matrizFija (n : ℕ) (v w : VectorR n) (i j : Fin (raiz n).card) : Trio :=
  ⟨corregida (inc n (raiz n)) (familiaRaiz n 0) (polar n (raiz n)) i j,
   cruce (inc n (raiz n)) univ (v + aporte1 n) i j,
   cruce (inc n (raiz n)) univ (w + aporte2 (n:=n) v) i j⟩

theorem analiticaMatriz (hn : 128 ≤ n) (i j : Fin (raiz n).card) :
    AnalyticAt ℝ (fun t => matrizR n t i j) 0 := by
  have hx : AnalyticAt ℝ (fun t => cruce (inc n (raiz n)) univ (respuestaEscala n t) i j) 0 :=
    Finset.analyticAt_sum (f:=fun a t => respuestaEscala n t a)
      (univ.filter (fun a => i ∈ inc n (raiz n) a ∧ j ∈ inc n (raiz n) a))
      (fun a _ => analiticaRespuesta hn a)
  exact hx.fun_add analyticAt_const

theorem datosMatriz (hn : 128 ≤ n) (i j : Fin (raiz n).card) :
    datoT (fun t => matrizR n t i j) = matrizFija n (masaJet 1 n) (masaJet 2 n) i j := by
  let S := univ.filter (fun a => i ∈ inc n (raiz n) a ∧ j ∈ inc n (raiz n) a)
  let g := polar n (raiz n)
  let c := g i*g j/(∑ k, g k^2)
  let f := fun t => ∑ a ∈ S, respuestaEscala n t a
  have h : AnalyticAt ℝ f 0 :=
    Finset.analyticAt_sum (f:=fun a t => respuestaEscala n t a) S (fun a _ => analiticaRespuesta hn a)
  have hc : AnalyticAt ℝ (fun _ : ℝ => c) 0 := analyticAt_const
  have he : (fun t => matrizR n t i j) = fun t => f t + c := rfl
  have h₁ : dM 1 (fun t => matrizR n t i j) = ∑ a ∈ S, (masaJet 1 n + aporte1 n) a := by
    rw [he,dMadd 1 h hc,show dM 1 (fun _ => c) = 0 by rw [dMs 0,dM0,deriv_const],add_zero]
    unfold f
    rw [dMsum S _ _ (analiticaRespuesta hn)]
    exact sum_congr rfl fun a _ => (datosRespuesta hn a).1
  have h₂ : dM 2 (fun t => matrizR n t i j) =
      ∑ a ∈ S, (masaJet 2 n + aporte2 (n:=n) (masaJet 1 n)) a := by
    rw [he,dMadd 2 h hc,show dM 2 (fun _ => c) = 0 by rw [dMs 1,deriv_const',dMs 0,dM0,deriv_const],add_zero]
    unfold f
    rw [dMsum S _ _ (analiticaRespuesta hn)]
    exact sum_congr rfl fun a _ => (datosRespuesta hn a).2
  have hz : respuestaEscala n 0 = familiaRaiz n 0 := by
    funext a
    simp [respuestaEscala]
  unfold datoT
  rw [h₁,h₂]
  simp only [matrizR,Matrix.of_apply,hz,matrizFija]
  rfl

theorem datosDetFis (hn : 128 ≤ n) :
    datoT (detEscala n) = determinanteT (matrizFija n (masaJet 1 n) (masaJet 2 n)) := by
  have h := datoDet (matrizR n) (analiticaMatriz hn)
  simp_rw [datosMatriz hn] at h
  exact h

def vecinosM (n : ℕ) (i : Fin (raiz n).card) :=
  univ.filter (fun a => i ∈ inc n (raiz n) a)

def sumaR (n : ℕ) (i : Fin (raiz n).card) (t : ℝ) :=
  (-1:ℝ) * ∑ a ∈ vecinosM n i, incrementoM n a t

def logR (n : ℕ) (i : Fin (raiz n).card) (t : ℝ) :=
  Real.log (1-sumaR n i t)

theorem origenSuma (n : ℕ) (i : Fin (raiz n).card) : sumaR n i 0 = 0 := by
  simp [sumaR,incrementoM,excesoM]

theorem analiticaSuma (hn : 128 ≤ n) (i : Fin (raiz n).card) :
    AnalyticAt ℝ (sumaR n i) 0 :=
  analyticAt_const.fun_mul (Finset.analyticAt_sum (f:=incrementoM n) (vecinosM n i)
    (fun a _ => analiticaExceso (fisAnalitica hn a) _))

theorem analiticaLogR (hn : 128 ≤ n) (i : Fin (raiz n).card) :
    AnalyticAt ℝ (logR n i) 0 :=
  (analyticAt_const.fun_sub (analiticaSuma hn i)).log (by simp [origenSuma])

theorem derivSuma (hn : 128 ≤ n) (i : Fin (raiz n).card) (k : ℕ) :
    dM k (sumaR n i) = (-1:ℝ) * ∑ a ∈ vecinosM n i, dM k (incrementoM n a) := by
  have h (a : Ind n (raiz n)) : AnalyticAt ℝ (incrementoM n a) 0 :=
    analiticaExceso (fisAnalitica hn a) _
  unfold sumaR
  rw [dMmul k _ (Finset.analyticAt_sum (f:=incrementoM n) (vecinosM n i)
    (fun a _ => h a)),dMsum _ _ _ h]

theorem ordenDiag (hn : 128 ≤ n) (k : ℕ) :
    dM k (diagEscala n) = ∑ i, dM k (logR n i) := by
  have he : diagEscala n =ᶠ[𝓝 (0:ℝ)] fun t => ∑ i, logR n i t := by
    filter_upwards [puntoCerca hn] with t ht
    refine sum_congr rfl (fun i _ => ?_)
    have hq : ∑ a ∈ vecinosM n i, ramaM n a t = 1 := ht.eq i (mem_univ _)
    have hr (a : Ind n (raiz n)) : respuestaEscala n t a =
        ramaM n a t + incrementoM n a t := congrFun (respuestaM a) t
    simp only [cruce,and_self,hr,logR,sumaR,sum_add_distrib]
    unfold vecinosM at hq ⊢
    rw [hq,neg_one_mul,sub_neg_eq_add]
  rw [dMc k he,dMsum univ _ _ (analiticaLogR hn)]

def datoLinea (n : ℕ) (v w : VectorR n) (i : Fin (raiz n).card) : Trio :=
  let a := ∑ b ∈ vecinosM n i, aporte1 n b
  let b := ∑ c ∈ vecinosM n i, aporte2 (n:=n) v c
  let c := ∑ d ∈ vecinosM n i, aporte3 (n:=n) v w d
  ⟨a,b-a^2,c-3*a*b+2*a^3⟩

theorem derivLogR {u : ℝ → ℝ} (h : AnalyticAt ℝ u 0) (hz : u 0 = 0) :
    dM 1 (fun t => Real.log (1-u t)) = -dM 1 u ∧
    dM 2 (fun t => Real.log (1-u t)) = -dM 2 u - (dM 1 u)^2 ∧
    dM 3 (fun t => Real.log (1-u t)) = -dM 3 u - 3*dM 1 u*dM 2 u - 2*(dM 1 u)^3 := by
  have ha := (analiticaR h hz).deriv
  have h₁ : deriv (restoLog u) 0 = 0 := by
    simpa only [dM0,dMs 0,hz,zero_mul,sub_zero] using (ordenR h hz 0)
  have h₂ : dM 2 (restoLog u) = -(dM 1 u)^2 := by
    rw [ordenR h hz 1,dMp1 h ha,dMp1 h h.deriv,h₁,hz]
    simp only [dMs 0,dM0]
    ring
  have he : (fun t => Real.log (1-u t)) = fun t => restoLog u t - u t := by
    funext t
    simp [restoLog]
  rw [he,dMsub 1 (analiticaR h hz) h,dMsub 2 (analiticaR h hz) h,
    dMsub 3 (analiticaR h hz) h,h₂,(ordenesR h hz).1,dMs 0 (restoLog u),dM0,h₁]
  constructor
  · ring
  · constructor <;> ring

theorem datosLinea (hn : 128 ≤ n) (i : Fin (raiz n).card) :
    dM 1 (logR n i) = (datoLinea n (masaJet 1 n) (masaJet 2 n) i).base ∧
    dM 2 (logR n i) = (datoLinea n (masaJet 1 n) (masaJet 2 n) i).uno ∧
    dM 3 (logR n i) = (datoLinea n (masaJet 1 n) (masaJet 2 n) i).dos := by
  obtain ⟨h₁,h₂,h₃⟩ := derivLogR (analiticaSuma hn i) (origenSuma n i)
  unfold logR
  rw [h₁,h₂,h₃,derivSuma hn i 1,derivSuma hn i 2,derivSuma hn i 3]
  simp only [datoLinea,fun a => (datosExceso hn a).1,fun a => (datosExceso hn a).2.1,
    fun a => (datosExceso hn a).2.2]
  constructor
  · ring
  · constructor <;> ring

def dFija (n : ℕ) (v w : VectorR n) : Trio :=
  ⟨∑ i, (datoLinea n v w i).base, ∑ i, (datoLinea n v w i).uno, ∑ i, (datoLinea n v w i).dos⟩

theorem datosDiagonal (hn : 128 ≤ n) :
    dM 1 (diagEscala n) = (dFija n (masaJet 1 n) (masaJet 2 n)).base ∧
    dM 2 (diagEscala n) = (dFija n (masaJet 1 n) (masaJet 2 n)).uno ∧
    dM 3 (diagEscala n) = (dFija n (masaJet 1 n) (masaJet 2 n)).dos := by
  rw [ordenDiag hn 1,ordenDiag hn 2,ordenDiag hn 3]
  exact ⟨sum_congr rfl (fun i _ => (datosLinea hn i).1),
    sum_congr rfl (fun i _ => (datosLinea hn i).2.1),
    sum_congr rfl (fun i _ => (datosLinea hn i).2.2)⟩

def fijoUno (n : ℕ) (v w : VectorR n) :=
  let D := dFija n v w
  let T := determinanteT (matrizFija n v w)
  D.uno/(4*(n:ℝ)) + (T.uno/T.base - D.base)/2

def fijoDos (n : ℕ) (v w : VectorR n) :=
  let D := dFija n v w
  let T := determinanteT (matrizFija n v w)
  D.dos/(12*(n:ℝ)) + (T.dos/T.base - (T.uno/T.base)^2 - D.uno)/4

theorem matricesFijas (hn : 128 ≤ n) (hp : 0 < detFis n) (hj : AnalyticAt ℝ (campoJ n) 0) :
    matrizT 1 n = fijoUno n (masaJet 1 n) (masaJet 2 n) ∧
    matrizT 2 n = fijoDos n (masaJet 1 n) (masaJet 2 n) := by
  have hd : AnalyticAt ℝ (detEscala n) 0 := regularDet (M:=matrizR n) (analiticaMatriz hn)
  have hp' : 0 < detEscala n 0 := by rw [fo_detCero]; exact hp
  have ha : AnalyticAt ℝ (diagEscala n) 0 := by
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have hH := (analiticaH hn).fun_div (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (n:ℝ)) 0) hn'
    have h : AnalyticAt ℝ (fun t => 2*(n:ℝ)*(entropiaEscala n t/n - campoJ n t)) 0 :=
      analyticAt_const.fun_mul (hH.fun_sub hj)
    apply h.congr
    exact Eventually.of_forall (fun t => by simp [campoJ]; field_simp)
  have hB (k : ℕ) :
      bfis.coef k n =
        ((dM k (fun t => Real.log (detEscala n t)) - dM k (diagEscala n))/2)/(k.factorial:ℝ) := by
    change dM k (fun t => (Real.log (detEscala n t)-diagEscala n t)/2)/(k.factorial:ℝ) = _
    rw [dMdiv k 2 ((hd.log hp').fun_sub ha),dMsub k (hd.log hp') ha]
  obtain ⟨hl₁,hl₂⟩ := dosLogM hd hp'
  obtain ⟨hd₁,hd₂,hd₃⟩ := datosDiagonal hn
  unfold matrizT fijoUno fijoDos
  rw [hB 1,hB 2,hl₁,hl₂,hd₁,hd₂,hd₃,← datosDetFis hn]
  norm_num [datoT,Nat.factorial]
  constructor <;> ring

/-- El mismo inverso del Gram corregido se usa en las dos resoluciones. -/
def gramCero (n : ℕ) : Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℝ :=
  Matrix.of (corregida (inc n (raiz n)) (familiaRaiz n 0) (polar n (raiz n)))

def proyM (n : ℕ) : VectorR n →L[ℝ] VectorR n :=
  LinearMap.toContinuousLinearMap
    (restaMargen (inc n (raiz n)) (familiaRaiz n 0) (gramCero n)⁻¹)

/-- Cualquier proyector admitido por la interfaz es la misma aplicación
explícita. Basta la ortogonalidad a todas las tangentes. -/
theorem unicaProyeccion (hn : 128 ≤ n) (hd : 0 < detFis n)
    {P : VectorR n →L[ℝ] VectorR n} (hp : EsProyector n (familiaRaiz n 0) P) :
    proyM n = P := by
  let A := inc n (raiz n)
  let q := familiaRaiz n 0
  let g := polar n (raiz n)
  let M := gramCero n
  have hm : 0 < M.det := by
    unfold M gramCero
    rw [familiaRaiz,mul_zero]
    exact hd
  have hg : (∑ j, g j ^ 2) ≠ 0 := by
    unfold g
    rw [polarRaiz]
    have hn' : 0 < n := by omega
    positivity
  apply ContinuousLinearMap.ext
  intro x
  let w := (M⁻¹).mulVec (ReinasMascara.margen A univ x)
  have hw : M.mulVec w = ReinasMascara.margen A univ x := by
    unfold w
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm.ne'),Matrix.one_mulVec]
  have ht : Tangente (proyM n x) :=
    anulaCalibre (a:=A) (q:=q) (g:=g) (x:=x) (fq_nula n (raiz n)) hg hw
  apply determinaP (perfilOrigen hn).pos hp ht
  intro y hy
  refine Eq.trans ?_ (parNulo hy (-w))
  refine sum_congr rfl (fun a _ => ?_)
  change y a * ((x a - q a * ReinasMascara.lectura A w a - x a)/q a) =
    y a * ReinasMascara.lectura A (-w) a
  have he : ReinasMascara.lectura A (-w) a = -ReinasMascara.lectura A w a := by
    simp only [ReinasMascara.lectura,Pi.neg_apply,sum_neg_distrib]
  have hq : 0 < q a := (perfilOrigen hn).pos a
  rw [he]
  field_simp
  ring

def vM (n : ℕ) := proyM n (fuenteUno n)
def wM (n : ℕ) := proyM n (fuenteDos n (vM n))

def mediaFija (F : ℝ → ℝ → ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ a ∈ interiorT n, F ((n:ℝ)*familiaRaiz n 0 a) ((n:ℝ)*vM n a) ((n:ℝ)*wM n a)) / (n:ℝ)^2

def estaticaUno (n : ℕ) := mediaFija polUno n + fijoUno n (vM n) (wM n)
def estaticaDos (n : ℕ) := mediaFija polDos n + fijoDos n (vM n) (wM n)

/-- Forma estática de D1, sin derivadas ni familia de equilibrio fuera del origen. -/
def MallaFija : Prop :=
  ∃ d₀ d₁ : ℝ, Plano estaticaUno d₀ ∧ Tendsto estaticaDos atTop (𝓝 d₁)

theorem filasFijas :
    ∀ᶠ n : ℕ in atTop, filaUno n = estaticaUno n ∧ filaDos n = estaticaDos n := by
  filter_upwards [eventually_ge_atTop 128,detFisPos,regularEventual] with n hn hd hr
  have he : ∃ P, EsProyector n (familiaRaiz n 0) P :=
    proyectorRaiz (by omega) (perfilOrigen hn) hd rfl
  have hp : EsProyector n (familiaRaiz n 0) (proyM n) := by
    obtain ⟨P,hP⟩ := he
    rw [unicaProyeccion hn hd hP]
    exact hP
  have h (F : ℝ → ℝ → ℝ → ℝ) : mediaM F n = mediaFija F n := mediaPorProyector hn hp F
  obtain ⟨hv,hw⟩ := dosProyecciones hn hp
  obtain ⟨h₁,h₂⟩ := matricesFijas hn hd hr.1
  rw [filaUno,filaDos,h,h,h₁,h₂,hv,hw]
  exact ⟨rfl,rfl⟩

theorem mallaFijaIff : LeyFilasEstacionarias ↔ MallaFija := by
  rw [mallaIff]
  have e : filaUno =ᶠ[atTop] estaticaUno := filasFijas.mono fun _ h => h.1
  have f : filaDos =ᶠ[atTop] estaticaDos := filasFijas.mono fun _ h => h.2
  constructor
  · rintro ⟨a,b,h,g⟩
    exact ⟨a,b,cambiaPlano e h,g.congr' f⟩
  · rintro ⟨a,b,h,g⟩
    exact ⟨a,b,cambiaPlano e.symm h,g.congr' f.symm⟩

end
end ReinasTasas

