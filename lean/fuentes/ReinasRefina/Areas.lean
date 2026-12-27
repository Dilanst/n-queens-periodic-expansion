import ReinasRefina.Regular

namespace ReinasRefina
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasTaylor
open ReinasMetas.Malla
open scoped Classical
noncomputable section
open MeasureTheory
set_option maxHeartbeats 400000
variable {n m : ℕ}

/-- Dos integrales con extremos móviles. Se recortan ambas primitivas
al solapamiento y sólo allí se compara la diferencia de sus derivadas.
También se admiten intervalos degenerados y disjuntos. -/
theorem diferenciaArea {a b c d B ρ : ℝ} {f g : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hcd : c ≤ d) (hf : Cero a b B f) (hg : Cero c d B g)
    (hi : |c-a| ≤ ρ) (hs : |d-b| ≤ ρ)
    (he : ∀ t, t ∈ Set.Icc a b → t ∈ Set.Icc c d → |g t - f t| ≤ B*ρ) :
    |areaC c d g - areaC a b f| ≤ 5*B*ρ := by
  obtain ⟨F,_,hF⟩ := ReinasTaylor.primitiva hab hf.1 hf.2.2
  obtain ⟨G,_,hG⟩ := ReinasTaylor.primitiva hcd hg.1 hg.2.2
  rw [areaPrimitivaC hab hF,areaPrimitivaC hcd hG]
  have hρ := (abs_nonneg _).trans hi
  have hB := hf.1
  have h0 := mul_nonneg hB hρ
  have lf := lipDer hF hf.2.1
  have lg := lipDer hG hg.2.1
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  let l := max a c
  let r := min b d
  have al : a ≤ l := le_max_left _ _
  have cl : c ≤ l := le_max_right _ _
  have rb : r ≤ b := min_le_left _ _
  have rd : r ≤ d := min_le_right _ _
  by_cases hlr : l ≤ r
  · have lb := hlr.trans rb
    have ld := hlr.trans rd
    have ar := al.trans hlr
    have cr := cl.trans hlr
    have hfg := (hG.recorte cl rd).resta (hF.recorte al rb)
    have hmid := lipDer hfg (B:=B*ρ) (fun t ht =>
      he t ⟨al.trans ht.1,ht.2.trans rb⟩ ⟨cl.trans ht.1,ht.2.trans rd⟩)
      l ⟨le_rfl,hlr⟩ r ⟨hlr,le_rfl⟩
    have m := abs_le.mp (hmid.trans (mul_le_of_le_one_right h0
      (by rw [abs_of_nonneg (sub_nonneg.mpr hlr)]; linarith)))
    have a₁ := lf a ⟨le_rfl,hab⟩ l ⟨al,lb⟩
    have a₂ := lg c ⟨le_rfl,hcd⟩ l ⟨cl,ld⟩
    have b₁ := lf r ⟨ar,rb⟩ b ⟨hab,le_rfl⟩
    have b₂ := lg r ⟨cr,rd⟩ d ⟨hcd,le_rfl⟩
    have a₃ : |l-a| ≤ ρ := by rw [abs_of_nonneg (sub_nonneg.mpr al)]; unfold l; rw [max_def]; split <;> linarith
    have a₄ : |l-c| ≤ ρ := by rw [abs_of_nonneg (sub_nonneg.mpr cl)]; unfold l; rw [max_def]; split <;> linarith
    have b₃ : |b-r| ≤ ρ := by rw [abs_of_nonneg (sub_nonneg.mpr rb)]; unfold r; rw [min_def]; split <;> linarith
    have b₄ : |d-r| ≤ ρ := by rw [abs_of_nonneg (sub_nonneg.mpr rd)]; unfold r; rw [min_def]; split <;> linarith
    have x := abs_le.mp (a₁.trans (mul_le_mul_of_nonneg_left a₃ hB))
    have y := abs_le.mp (a₂.trans (mul_le_mul_of_nonneg_left a₄ hB))
    have u := abs_le.mp (b₁.trans (mul_le_mul_of_nonneg_left b₃ hB))
    have v := abs_le.mp (b₂.trans (mul_le_mul_of_nonneg_left b₄ hB))
    rw [abs_le]
    constructor <;> linarith only [x.1,x.2,y.1,y.2,u.1,u.2,v.1,v.2,m.1,m.2]
  · have hlen : b-a ≤ ρ ∧ d-c ≤ ρ := by
      unfold l r at hlr
      rw [max_def,min_def] at hlr
      split_ifs at hlr <;> constructor <;> linarith
    have h₁ := lf a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩
    have h₂ := lg c ⟨le_rfl,hcd⟩ d ⟨hcd,le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h₁
    rw [abs_of_nonneg (sub_nonneg.mpr hcd)] at h₂
    refine (abs_sub _ _).trans ?_
    have x := h₁.trans (mul_le_mul_of_nonneg_left hlen.1 hB)
    have y := h₂.trans (mul_le_mul_of_nonneg_left hlen.2 hB)
    linarith only [x,y,h0]

theorem regularSeccion {u v B : ℝ} (l r : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hB : 0 ≤ B)
    (hl : Lip u v 1 l) (hr : Lip u v 1 r)
    (ht : ∀ x ∈ Set.Icc u v, 0 ≤ l x ∧ l x ≤ r x ∧ r x ≤ 1)
    (hc : ∀ x ∈ Set.Icc u v, Cero (l x) (r x) B (F x))
    (he : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, ∀ t,
      t ∈ Set.Icc (l x) (r x) → t ∈ Set.Icc (l y) (r y) → |F y t - F x t| ≤ B*|y-x|) :
    Cero u v (5*B) (fun x => areaC (l x) (r x) (F x)) := by
  refine ⟨by positivity,?_,?_⟩
  · intro x hx
    obtain ⟨ha,hab,hb⟩ := ht x hx
    have hf := hc x hx
    obtain ⟨G,_,hG⟩ := ReinasTaylor.primitiva hab hf.1 hf.2.2
    change |areaC (l x) (r x) (F x)| ≤ 5*B
    rw [areaPrimitivaC hab hG]
    have h := lipDer hG hf.2.1 (l x) ⟨le_rfl,hab⟩ (r x) ⟨hab,le_rfl⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact h.trans ((mul_le_of_le_one_right hB (by linarith)).trans (by linarith))
  · intro x hx y hy
    obtain ⟨ha,hab,hb⟩ := ht x hx
    have h₁ := hl x hx y hy
    have h₂ := hr x hx y hy
    rw [one_mul] at h₁ h₂
    exact diferenciaArea ha hab hb (ht y hy).2.1 (hc x hx) (hc y hy) h₁ h₂ (he x hx y hy)

theorem unoFijo (u v x : ℝ) : Lip u v 1 (fun _ => x) := by
  intro s _ t _
  rw [sub_self,abs_zero,one_mul]
  exact abs_nonneg _

theorem unoId (u v : ℝ) : Lip u v 1 (fun x => x) := by
  intro s _ t _
  rw [one_mul]

theorem unoMax (u v : ℝ) {f : ℝ → ℝ} (h : Lip u v 1 f) :
    Lip u v 1 (fun t => max 0 (f t)) := by
  intro x hx y hy
  have e := abs_le.mp (h x hx y hy)
  simp only [abs_le,max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (y-x)]

theorem unoMin (u v : ℝ) {f : ℝ → ℝ} (h : Lip u v 1 f) :
    Lip u v 1 (fun t => min 1 (f t)) := by
  intro x hx y hy
  have e := abs_le.mp (h x hx y hy)
  simp only [abs_le,min_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (y-x)]

theorem unoMas (u v d : ℝ) : Lip u v 1 (fun x => d+x) := by
  intro s _ t _
  rw [show d+t-(d+s) = t-s by ring,one_mul]

theorem unoMenos (u v d : ℝ) : Lip u v 1 (fun x => d-x) := by
  intro s _ t _
  rw [show d-t - (d-s) = s-t by ring,abs_sub_comm,one_mul]

section Cotas
variable {Q : Perfil} {B : ℝ}

theorem cotaFilaArea (h : CotaM Q B) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Cero 0 1 B (campoM Q x) :=
  h 0 1 (fun _ => x) (fun t => t) (fun _ _ => hx) (fun _ h => h) (unoFijo _ _ _) (unoId _ _)

theorem cotaColumnaArea (h : CotaM Q B) (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    Cero 0 1 B (fun x => campoM Q x y) :=
  h 0 1 (fun t => t) (fun _ => y) (fun _ h => h) (fun _ _ => hy) (unoId _ _) (unoFijo _ _ _)

theorem regularFila (hb : 0 ≤ B) (h : CotaM Q B) : Cero 0 1 (5*B) (filaC Q) := by
  refine regularSeccion (fun _ => 0) (fun _ => 1) (campoM Q) hb (unoFijo _ _ _) (unoFijo _ _ _)
    (fun _ _ => ⟨le_rfl,zero_le_one,le_rfl⟩) (cotaFilaArea h) ?_
  intro x hx y hy z hz _
  exact (cotaColumnaArea h z hz).2.2 _ hx _ hy

theorem regularColumna (hb : 0 ≤ B) (h : CotaM Q B) : Cero 0 1 (5*B) (columnaC Q) := by
  refine regularSeccion (fun _ => 0) (fun _ => 1) (fun y x => campoM Q x y) hb
    (unoFijo _ _ _) (unoFijo _ _ _) (fun _ _ => ⟨le_rfl,zero_le_one,le_rfl⟩)
    (cotaColumnaArea h) ?_
  intro x hx y hy z hz _
  exact (cotaFilaArea h z hz).2.2 _ hx _ hy

theorem regularDiferencia (hb : 0 ≤ B) (h : CotaM Q B) : Cero (-1) 1 (5*B) (diferenciaC Q) := by
  have dominio {d t : ℝ} (ht : t ∈ Set.Icc (max 0 (-d)) (min 1 (1-d))) :
      d+t ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨ha,hb⟩ := max_le_iff.mp ht.1
    obtain ⟨hc,he⟩ := le_min_iff.mp ht.2
    exact ⟨⟨by linarith,by linarith⟩,ha,hc⟩
  refine regularSeccion (fun d => max 0 (-d)) (fun d => min 1 (1-d))
    (fun d t => campoM Q (d+t) t) hb ?_ (unoMin _ _ (unoMenos _ _ _)) ?_ ?_ ?_
  · simpa only [zero_sub] using unoMax (-1) 1 (unoMenos _ _ 0)
  · intro d hd
    obtain ⟨h₁,h₂⟩ := hd
    exact ⟨le_max_left _ _,max_le (le_min zero_le_one (by linarith))
      (le_min (by linarith) (by linarith)),min_le_left _ _⟩
  · intro d _
    exact h _ _ (fun t => d+t) (fun t => t) (fun _ ht => (dominio ht).1)
      (fun _ ht => (dominio ht).2) (unoMas _ _ _) (unoId _ _)
  · intro x _ y _ t hx hy
    have e := (cotaColumnaArea h t (dominio hx).2).2.2 _ (dominio hx).1 _ (dominio hy).1
    rw [show y+t-(x+t) = y-x by ring] at e
    exact e

theorem regularSuma (hb : 0 ≤ B) (h : CotaM Q B) : Cero 0 2 (5*B) (sumaC Q) := by
  have dominio {d t : ℝ} (ht : t ∈ Set.Icc (max 0 (d-1)) (min 1 d)) :
      d-t ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨ha,hb⟩ := max_le_iff.mp ht.1
    obtain ⟨hc,he⟩ := le_min_iff.mp ht.2
    exact ⟨⟨by linarith,by linarith⟩,ha,hc⟩
  refine regularSeccion (fun d => max 0 (d-1)) (fun d => min 1 d)
    (fun d t => campoM Q (d-t) t) hb (unoMax _ _ ?_) (unoMin _ _ (unoId _ _)) ?_ ?_ ?_
  · intro s _ t _
    rw [show t-1-(s-1) = t-s by ring,one_mul]
  · intro d hd
    obtain ⟨h₁,h₂⟩ := hd
    exact ⟨le_max_left _ _,max_le (le_min zero_le_one h₁)
      (le_min (by linarith) (by linarith)),min_le_left _ _⟩
  · intro d _
    exact h _ _ (fun t => d-t) (fun t => t) (fun _ ht => (dominio ht).1)
      (fun _ ht => (dominio ht).2) (unoMenos _ _ _) (unoId _ _)
  · intro x _ y _ t hx hy
    have e := (cotaColumnaArea h t (dominio hx).2).2.2 _ (dominio hx).1 _ (dominio hy).1
    rw [show y-t-(x-t) = y-x by ring] at e
    exact e

end Cotas

/-- Un solo coste para las cuatro áreas del perfil al cuadrado,
incluidos los tramos de longitud cero en los extremos oblicuos. -/
theorem regularAreas {P : Perfil} (hp : Fisico P) :
    ∃ B : ℝ, 0 ≤ B ∧ Cero 0 1 B (filaC (perfilPot P 2)) ∧
      Cero 0 1 B (columnaC (perfilPot P 2)) ∧
      Cero (-1) 1 B (diferenciaC (perfilPot P 2)) ∧
      Cero 0 2 B (sumaC (perfilPot P 2)) := by
  obtain ⟨A,hA⟩ := cotaM hp
  have ha := (cotaFilaArea hA 0 ⟨le_rfl,zero_le_one⟩).1
  have hb := costePotPos ha 0 2
  have h : CotaM (perfilPot P 2) (costePot 0 A 2) := by
    intro l r x y hx hy h₁ h₂
    simp only [campoPot]
    exact suavePot (p:=0) (hA _ _ _ _ hx hy h₁ h₂) 2
  refine ⟨5*costePot 0 A 2,by positivity,regularFila hb h,regularColumna hb h,
    regularDiferencia hb h,regularSuma hb h⟩

theorem cambioAreas {P : Perfil} (hp : Fisico P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m : ℕ} (p : PuntoV n) (q : PuntoV m),
      |medio q.1 - medio p.1| ≤ 3/(n:ℝ) → |medio q.2 - medio p.2| ≤ 3/(n:ℝ) →
      |cuatroAreas (perfilPot P 2) (medio q.1) (medio q.2) -
        cuatroAreas (perfilPot P 2) (medio p.1) (medio p.2)| ≤ C/n := by
  obtain ⟨B,hb,hr,hc,hd,hs⟩ := regularAreas hp
  refine ⟨18*B,by positivity,?_⟩
  intro n m p q hx hy
  have d {k : ℕ} (r : PuntoV k) : medio r.1 - medio r.2 ∈ Set.Icc (-1:ℝ) 1 := by
    obtain ⟨a,b⟩ := geoMedio r.1
    obtain ⟨c,e⟩ := geoMedio r.2
    constructor <;> linarith only [a,b,c,e]
  have s {k : ℕ} (r : PuntoV k) : medio r.1 + medio r.2 ∈ Set.Icc (0:ℝ) 2 := by
    obtain ⟨a,b⟩ := geoMedio r.1
    obtain ⟨c,e⟩ := geoMedio r.2
    constructor <;> linarith only [a,b,c,e]
  have h₁ := (hr.2.2 _ (geoMedio p.1) _ (geoMedio q.1)).trans (mul_le_mul_of_nonneg_left hx hb)
  have h₂ := (hc.2.2 _ (geoMedio p.2) _ (geoMedio q.2)).trans (mul_le_mul_of_nonneg_left hy hb)
  have h₃ := hd.2.2 _ (d p) _ (d q)
  rw [show medio q.1 - medio q.2 - (medio p.1 - medio p.2) =
    medio q.1 - medio p.1 - (medio q.2 - medio p.2) by ring] at h₃
  have h₄ := hs.2.2 _ (s p) _ (s q)
  rw [add_sub_add_comm] at h₄
  have u := h₃.trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hx hy)) hb)
  have v := h₄.trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hx hy)) hb)
  rw [cuatroAreas,cuatroAreas,add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  refine le_trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) u)) v) ?_
  exact le_of_eq (by ring)

end
end ReinasRefina
