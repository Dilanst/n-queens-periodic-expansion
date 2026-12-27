import ReinasTercero.TerceroMeta
import ReinasEstabilidad.Fisica

/-! # El perfil físico tiene las simetrías del cuadrado: `LeySimetria`. Demostrada.

La unicidad `perfilUnico` se aplica a tres imágenes del perfil: el traspuesto, el giro de media vuelta y, sólo
entonces, la reflexión en las filas. El orden importa: la reflexión no es normal hasta saber que
fila(1 − t) = fila(t). Los cambios de variable se escriben en `Area`, con sus extremos. -/
namespace ReinasTercero
open Set ReinasTaylor ReinasGanancia ReinasEstabilidad
noncomputable section

/-! ## 1. Cambios de variable en `Area` -/

/-- Al recorrer [0, 1] al revés la integral no cambia. -/
theorem si_reves {f : ℝ → ℝ} {z : ℝ} (h : Integral f z) : Integral (fun t => f (1-t)) z := by
  obtain ⟨G,hG,rfl⟩ := h
  refine ⟨fun t => -G (1-t),fun x hx ε hε => ?_,by simp [sub_eq_add_neg,add_comm]⟩
  obtain ⟨δ,hδ,h⟩ := hG (1-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩ ε hε
  refine ⟨δ,hδ,fun y hy hyx => ?_⟩
  have e : 1-y-(1-x) = -(y-x) := by ring
  have k := h (1-y) ⟨by linarith [hy.2],by linarith [hy.1]⟩ (by rwa [e,abs_neg])
  rw [e,abs_neg] at k
  rw [show -G (1-y) - -G (1-x) - f (1-x)*(y-x) = -(G (1-y) - G (1-x) - f (1-x) * -(y-x)) by ring,abs_neg]
  exact k

/-- Traslación: y = y' + τ. -/
theorem si_traslada {l r z : ℝ} {f : ℝ → ℝ} (h : Area l r f z) (τ : ℝ) :
    Area (l-τ) (r-τ) (fun y => f (y+τ)) z := by
  unfold Area at h ⊢
  have e : (fun t => (r-τ-(l-τ)) * f (l-τ+(r-τ-(l-τ))*t+τ)) = fun t => (r-l)*f (l+(r-l)*t) := by
    funext t
    rw [show r-τ-(l-τ) = r-l by ring,show l-τ+(r-l)*t+τ = l+(r-l)*t by ring]
  rwa [e]

/-- Reflexión: y = τ − y'. Los extremos se cambian entre sí. -/
theorem si_voltea {l r z : ℝ} {f : ℝ → ℝ} (h : Area l r f z) (τ : ℝ) :
    Area (τ-r) (τ-l) (fun y => f (τ-y)) z := by
  unfold Area at h ⊢
  have e : (fun t => (τ-l-(τ-r)) * f (τ-(τ-r+(τ-l-(τ-r))*t))) = fun t => (r-l)*f (l+(r-l)*(1-t)) := by
    funext t
    rw [show τ-l-(τ-r) = r-l by ring,show τ-(τ-r+(r-l)*t) = l+(r-l)*(1-t) by ring]
  rw [e]
  exact si_reves h

/-- Una ecuación del sistema, leída en otra etiqueta. -/
theorem si_ecuacion {L R L' R' : ℤ} {σ : ℝ} {f u v f' u' v' : ℝ → ℝ} {F F' : Peso}
    (h : Ecuacion L R σ f u v F) (m : ℝ → ℝ) (hm : ∀ x ∈ Icc (L':ℝ) R', m x ∈ Icc (L:ℝ) R)
    (hf : ∀ x, f' x = f (m x))
    (ha : ∀ x I, Area (u (m x)) (v (m x)) (F (m x)) I → Area (u' x) (v' x) (F' x) I) :
    Ecuacion L' R' σ f' u' v' F' := by
  intro x hx
  obtain ⟨I,a,b,c⟩ := h (m x) (hm x hx)
  exact ⟨I,ha x I a,b,(hf x).trans c⟩

/-- Un factor lipschitziano, leído en una etiqueta girada o trasladada. -/
theorem si_cero {a b a' b' : ℝ} {f : ℝ → ℝ} (h : ∃ B, Cero a b B f) (m : ℝ → ℝ)
    (hm : ∀ x ∈ Icc a' b', m x ∈ Icc a b) (hi : ∀ x y, |m y - m x| = |y - x|) :
    ∃ B, Cero a' b' B fun x => f (m x) := by
  obtain ⟨B,h0,h1,h2⟩ := h
  exact ⟨B,h0,fun x hx => h1 _ (hm x hx),fun x hx y hy =>
    (h2 _ (hm x hx) _ (hm y hy)).trans_eq (by rw [hi])⟩

/-! ## 2. Tres imágenes del perfil -/

/-- El traspuesto. -/
def si_traspuesto (P : Perfil) : Perfil := ⟨P.columna,P.fila,fun d => P.resta (-d),P.suma⟩

/-- El giro de media vuelta. -/
def si_giro (P : Perfil) : Perfil :=
  ⟨fun r => P.fila (1-r),fun c => P.columna (1-c),fun d => P.resta (-d),fun q => P.suma (2-q)⟩

/-- La reflexión en las filas: cambia entre sí las dos oblicuas. -/
def si_espejo (P : Perfil) : Perfil :=
  ⟨fun r => P.fila (1-r),P.columna,fun d => P.suma (1-d),fun q => P.resta (1-q)⟩

variable {P : Perfil}

theorem si_opuesta (x y : ℝ) : |(-y) - (-x)| = |y-x| := by
  rw [show -y - -x = -(y-x) by ring,abs_neg]

theorem si_desde (τ x y : ℝ) : |(τ-y) - (τ-x)| = |y-x| := by
  rw [show τ-y-(τ-x) = -(y-x) by ring,abs_neg]

/-- La etiqueta nueva queda en su dominio. -/
macro "si_dentro" : tactic => `(tactic| (
  intro x hx
  simp only [mem_Icc] at hx ⊢
  push_cast at hx ⊢
  constructor <;> linarith [hx.1,hx.2]))

theorem si_fisicoTraspuesto (hp : Fisico P) : Fisico (si_traspuesto P) where
  r := hp.c
  c := hp.r
  d := si_cero hp.d (fun d => -d) (by si_dentro) si_opuesta
  s := hp.s
  fila := si_ecuacion hp.columna (fun x => x) (fun _ h => h) (fun _ => rfl) fun x I h => by
    convert h using 1
    funext y
    simp only [si_traspuesto]
    rw [show -(x-y) = y-x by ring,add_comm x y]
  columna := si_ecuacion hp.fila (fun x => x) (fun _ h => h) (fun _ => rfl) fun y I h => by
    convert h using 1
    funext x
    simp only [si_traspuesto]
    rw [show -(x-y) = y-x by ring,add_comm x y]
  resta := si_ecuacion hp.resta (fun d => -d) (by si_dentro) (fun _ => rfl)
    fun d I h => by
      have k := si_traslada h d
      have e1 : max 0 (- -d) - d = max 0 (-d) := by
        rw [neg_neg,← max_sub_sub_right,zero_sub,sub_self,max_comm]
      have e2 : min 1 (1 - -d) - d = min 1 (1-d) := by
        rw [← min_sub_sub_right,show 1 - -d - d = 1 by ring,min_comm]
      rw [e1,e2] at k
      convert k using 1
      funext y
      simp only [si_traspuesto]
      rw [show -d+(y+d) = y by ring,show -d+2*(y+d) = d+2*y by ring,add_comm d y]
      ring
  suma := si_ecuacion hp.suma (fun q => q) (fun _ h => h) (fun _ => rfl) fun q I h => by
    have k := si_voltea h q
    have e1 : q - min 1 q = max 0 (q-1) := by
      rw [← max_sub_sub_left,sub_self,max_comm]
    have e2 : q - max 0 (q-1) = min 1 q := by
      rw [← min_sub_sub_left,sub_zero,show q-(q-1) = 1 by ring,min_comm]
    rw [e1,e2] at k
    convert k using 1
    funext y
    simp only [si_traspuesto]
    rw [show q-(q-y) = y by ring,show q-2*(q-y) = -(q-2*y) by ring]
    ring

theorem si_fisicoGiro (hp : Fisico P) : Fisico (si_giro P) where
  r := si_cero hp.r (fun r => 1-r) (by si_dentro) (si_desde 1)
  c := si_cero hp.c (fun r => 1-r) (by si_dentro) (si_desde 1)
  d := si_cero hp.d (fun d => -d) (by si_dentro) si_opuesta
  s := si_cero hp.s (fun q => 2-q) (by si_dentro) (si_desde 2)
  fila := si_ecuacion hp.fila (fun r => 1-r) (by si_dentro) (fun _ => rfl)
    fun x I h => by
      have k := si_voltea h 1
      rw [sub_self,sub_zero] at k
      convert k using 1
      funext y
      simp only [si_giro]
      rw [show 1-x-(1-y) = -(x-y) by ring,show 1-x+(1-y) = 2-(x+y) by ring]
  columna := si_ecuacion hp.columna (fun r => 1-r) (by si_dentro) (fun _ => rfl)
    fun y I h => by
      have k := si_voltea h 1
      rw [sub_self,sub_zero] at k
      convert k using 1
      funext x
      simp only [si_giro]
      rw [show 1-x-(1-y) = -(x-y) by ring,show 1-x+(1-y) = 2-(x+y) by ring]
  resta := si_ecuacion hp.resta (fun d => -d) (by si_dentro) (fun _ => rfl)
    fun d I h => by
      have k := si_voltea h 1
      have e1 : 1 - min 1 (1 - -d) = max 0 (-d) := by
        rw [← max_sub_sub_left,sub_self,show 1-(1 - -d) = -d by ring]
      have e2 : 1 - max 0 (- -d) = min 1 (1-d) := by
        rw [neg_neg,← min_sub_sub_left,sub_zero]
      rw [e1,e2] at k
      convert k using 1
      funext y
      simp only [si_giro]
      rw [show -d+(1-y) = 1-(d+y) by ring,show -d+2*(1-y) = 2-(d+2*y) by ring]
  suma := si_ecuacion hp.suma (fun q => 2-q) (by si_dentro) (fun _ => rfl)
    fun q I h => by
      have k := si_voltea h 1
      have e1 : 1 - min 1 (2-q) = max 0 (q-1) := by
        rw [← max_sub_sub_left,sub_self,show 1-(2-q) = q-1 by ring]
      have e2 : 1 - max 0 (2-q-1) = min 1 q := by
        rw [← min_sub_sub_left,sub_zero,show 1-(2-q-1) = q by ring]
      rw [e1,e2] at k
      convert k using 1
      funext y
      simp only [si_giro]
      rw [show 2-q-(1-y) = 1-(q-y) by ring,show 2-q-2*(1-y) = -(q-2*y) by ring]

theorem si_fisicoEspejo (hp : Fisico P) : Fisico (si_espejo P) where
  r := si_cero hp.r (fun r => 1-r) (by si_dentro) (si_desde 1)
  c := hp.c
  d := si_cero hp.s (fun d => 1-d) (by si_dentro) (si_desde 1)
  s := si_cero hp.d (fun q => 1-q) (by si_dentro) (si_desde 1)
  fila := si_ecuacion hp.fila (fun r => 1-r) (by si_dentro) (fun _ => rfl)
    fun x I h => by
      convert h using 1
      funext y
      simp only [si_espejo]
      rw [show 1-(x-y) = 1-x+y by ring,show 1-(x+y) = 1-x-y by ring]
      ring
  columna := si_ecuacion hp.columna (fun y => y) (fun _ h => h) (fun _ => rfl) fun y I h => by
    have k := si_voltea h 1
    rw [sub_self,sub_zero] at k
    convert k using 1
    funext x
    simp only [si_espejo]
    rw [show 1-(x-y) = 1-x+y by ring,show 1-(x+y) = 1-x-y by ring]
    ring
  resta := si_ecuacion hp.suma (fun d => 1-d) (by si_dentro) (fun _ => rfl)
    fun d I h => by
      rw [show 1-d-1 = -d by ring] at h
      convert h using 1
      funext y
      simp only [si_espejo]
      rw [show 1-(d+y) = 1-d-y by ring,show 1-(d+2*y) = 1-d-2*y by ring]
  suma := si_ecuacion hp.resta (fun q => 1-q) (by si_dentro) (fun _ => rfl)
    fun q I h => by
      rw [show -(1-q) = q-1 by ring,show 1-(1-q) = q by ring] at h
      convert h using 1
      funext y
      simp only [si_espejo]
      rw [show 1-(q-y) = 1-q+y by ring,show 1-(q-2*y) = 1-q+2*y by ring]

/-! ## 3. La ley -/

theorem leySimetria : LeySimetria := by
  intro P hp hn r hr c hc
  -- Traspuesto: la resta es par.
  have t := perfilUnico (si_fisicoTraspuesto hp) (fun t ht => (hn t ht).symm) hp hn
  have par : P.resta (c-r) = P.resta (r-c) := by
    have := t.2.2.1 (show r-c ∈ Icc (-1:ℝ) 1 from ⟨by linarith [hr.1,hc.2],by linarith [hr.2,hc.1]⟩)
    simpa only [si_traspuesto,neg_sub] using this
  -- Media vuelta: la fila es par alrededor de un medio.
  have g := perfilUnico (si_fisicoGiro hp)
    (fun t ht => hn (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩) hp hn
  have fil : ∀ t ∈ Icc (0:ℝ) 1, P.fila (1-t) = P.fila t := fun t ht => g.1 ht
  -- Reflexión en las filas, que ahora ya es normal: se cambian las dos oblicuas.
  have e := perfilUnico (si_fisicoEspejo hp) (fun t ht => (fil t ht).trans (hn t ht)) hp hn
  have sr : P.suma (1-r+c) = P.resta (r-c) := by
    have := e.2.2.1 (show r-c ∈ Icc (-1:ℝ) 1 from ⟨by linarith [hr.1,hc.2],by linarith [hr.2,hc.1]⟩)
    simp only [si_espejo] at this
    rwa [show 1-(r-c) = 1-r+c by ring] at this
  have rs : P.resta (1-r-c) = P.suma (r+c) := by
    have := e.2.2.2 (show r+c ∈ Icc (0:ℝ) 2 from ⟨by linarith [hr.1,hc.1],by linarith [hr.2,hc.2]⟩)
    simp only [si_espejo] at this
    rwa [show 1-(r+c) = 1-r-c by ring] at this
  constructor
  · unfold pP
    rw [par,hn c hc,← hn r hr,add_comm c r]
    ring
  · unfold pP
    rw [fil r hr,sr,rs]
    ring

end
end ReinasTercero
#print axioms ReinasTercero.leySimetria
