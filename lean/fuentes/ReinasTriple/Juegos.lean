import ReinasSaldo

/-! Una sola derivación para todos los juegos, con una fuente variable. -/
namespace ReinasTriple.Juegos
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior ReinasRefina ReinasFibras.Insercion
open ReinasRamas ReinasSaldo
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2800

variable {s : ℕ} {U : Atomos} {L R C : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ} {g : Atomos → ℂ → ℂ}

def suma (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (g : Atomos → ℂ → ℂ) (z : ℂ) :=
  ∑ T ∈ juegos U L, cambio x T z * g T z

def paso (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (g : Atomos → ℂ → ℂ) (T : Atomos) (z : ℂ) :=
  deriv (g T) z + ∑ a ∈ disponibles U L T, dx x z a * g (insert a T) z

def Regular (U : Atomos) (L : Finset ℕ) (g : Atomos → ℂ → ℂ) :=
  ∀ T ∈ juegos U L, AnalyticAt ℂ (g T) 0

theorem analitica (W : Camino U L R x P) (hg : Regular U L g) :
    AnalyticAt ℂ (suma U L x g) 0 := by
  unfold suma
  apply Finset.analyticAt_sum
  intro T hT
  have ht : AnalyticAt ℂ (cambio x T) 0 :=
    cambioAnalitico fun e he => W.pesos e ((seleccionCabe (enJuegos.mp hT)).1 he)
  exact ht.fun_mul (hg T hT)

theorem sigue (W : Camino U L R x P) (hg : Regular U L g) :
    Regular U L (paso U L x g) := by
  intro T hT
  unfold paso
  apply AnalyticAt.fun_add (hg T hT).deriv
  apply Finset.analyticAt_sum
  intro a ha
  have h := mem_filter.mp ha
  exact (W.pesos a h.1).deriv.fun_mul (hg _ (enJuegos.mpr h.2.2))

theorem cero (H : FondoAxial U L R C s) (x : Finset ℕ → ℂ → ℂ)
    (g : Atomos → ℂ → ℂ) : suma U L x g 0 = g ∅ 0 := by
  unfold suma
  rw [sum_eq_single_of_mem ∅ (vacia H)]
  · simp [cambio]
  intro T _ ht
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ht
  have h : cambio x T 0 = 0 := prod_eq_zero hi (sub_self _)
  rw [h,zero_mul]

theorem inicio (H : FondoAxial U L R C s) : disponibles U L ∅ = fibrasFila U L := by
  ext a
  exact mem_filter.trans ⟨And.left,fun ha => ⟨ha,by simp,enJuegos.mp (uno H ha)⟩⟩

theorem deriva (W : Camino U L R x P) (hg : Regular U L g) :
    deriv (suma U L x g) =ᶠ[𝓝 0] suma U L x (paso U L x g) := by
  have he : ∀ᶠ z in 𝓝 (0:ℂ), ∀ T ∈ juegos U L, HasDerivAt (g T) (deriv (g T) z) z := by
    rw [eventually_all_finset]
    exact fun T hT => (hg T hT).eventually_analyticAt.mono fun _ h => h.differentiableAt.hasDerivAt
  filter_upwards [entorno W.pesos,he] with z hx ht
  have hd (T : Atomos) (hT : T ∈ juegos U L) :
      HasDerivAt (cambio x T) (∑ e ∈ T, cambio x (T.erase e) z * dx x z e) z :=
    HasDerivAt.finset_prod (f:=fun e t => x e t - x e 0) (f':=dx x z) (u:=T)
      (fun e he => (hx e ((seleccionCabe (enJuegos.mp hT)).1 he)).sub_const _)
  have h := HasDerivAt.sum (u:=juegos U L) (fun T hT => (hd T hT).mul (ht T hT))
  refine (show HasDerivAt (suma U L x g) _ z from h).deriv.trans ?_
  simp only [sum_mul,sum_add_distrib]
  rw [borra U L (fun T e => cambio x (T.erase e) z * dx x z e * g T z),
      add_comm,← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [paso,mul_add,mul_sum]
  congr 1
  exact sum_congr rfl fun a ha => by rw [erase_insert (mem_filter.mp ha).2.1,mul_assoc]

/-- La recurrencia conserva la fuente y todos los índices de la selección. -/
theorem coef (W : Camino U L R x P) (hg : Regular U L g) (k : ℕ) :
    ((k:ℂ)+1)*jet (suma U L x g) (k+1) = jet (suma U L x (paso U L x g)) k :=
  (jetDeriv (analitica W hg) k).symm.trans (jetCongr (deriva W hg) k)

theorem primero (H : FondoAxial U L R C s) (W : Camino U L R x P) (hg : Regular U L g) :
    jet (suma U L x g) 1 =
    deriv (g ∅) 0 + ∑ a ∈ fibrasFila U L, dx x 0 a * g {a} 0 := by
  simpa only [Nat.cast_zero,zero_add,one_mul,jetCero,cero H,paso,inicio H] using coef W hg 0

theorem segundo (H : FondoAxial U L R C s) (W : Camino U L R x P) (hg : Regular U L g)
    (h0 : g ∅ = fun _ => 0) :
    2 * jet (suma U L x g) 2 =
    ∑ a ∈ fibrasFila U L, (2 * jet (x a) 2 * g {a} 0 +
      2 * dx x 0 a * deriv (g {a}) 0 +
      dx x 0 a * ∑ b ∈ disponibles U L {a}, dx x 0 b * g {b,a} 0) := by
  have hh : 2 * jet (suma U L x g) 2 = jet (suma U L x (paso U L x g)) 1 := by
    simpa [one_add_one_eq_two] using coef W hg 1
  have hq : paso U L x g ∅ =
      fun z => ∑ a ∈ fibrasFila U L, deriv (x a) z * g {a} z := by
    funext z
    simp [paso,h0,inicio H,dx]
  have hd := HasDerivAt.sum (u:=fibrasFila U L) (x:=(0:ℂ)) (fun a ha =>
    ((W.pesos a ha).deriv.differentiableAt.hasDerivAt).mul
      (hg _ (uno H ha)).differentiableAt.hasDerivAt)
  rw [hh,primero H W (sigue W hg),hq,hd.deriv,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have ha₂ : deriv (deriv (x a)) 0 = 2 * jet (x a) 2 := by
    simpa [jetSig _ 0,jetCero,dslope_same,one_add_one_eq_two] using jetDeriv (W.pesos a ha) 1
  simp only [paso,dx,ha₂]
  ring

end
end ReinasTriple.Juegos

