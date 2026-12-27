import ReinasEmpareja.Axial
namespace ReinasEmpareja.Segunda
open Finset Filter Topology ReinasInserta ReinasExtraccion ReinasCorrespondencia
open ReinasMetas.Exterior ReinasFibras.Insercion
open ReinasRefina (DatosRama)
open ReinasDiscos (columnasGram)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

variable {n s J p : ℕ} {L R C D : Finset ℕ} {B b K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ}

def pendiente (x : Finset ℕ → ℂ → ℂ) (a : Finset ℕ) := dslope (x a) 0

theorem segundo (f : ℂ → ℂ) : jet f 2 = deriv (dslope f 0) 0 := by
  rw [jetSig _ 1,jetSig _ 0,jetCero,dslope_same]

/-- El margen se lee antes de derivar. La suma de segundo grado de cada
línea coincide con el segundo coeficiente del germen constante uno. -/
theorem conserva (Y : DatosRama n s J p b B K r D L R C w) {i : ℕ} (hi : i ∈ L) :
    (∑ a ∈ fibrasFila (catalogo n D) L, if i ∈ a then
      dx (pendiente (viva L Y.x)) 0 a else 0) = 0 := by
  have he : (fun z => ∑ a ∈ ramaFila (catalogo n D) L i, viva L Y.x a z) =ᶠ[𝓝 0]
      (fun _ => (1:ℂ)) := Y.hm.mono fun _ hm => margenVivo hm i hi
  have hs := jetCongr he 2
  rw [ReinasExtraccion.jetFinito (ramaFila (catalogo n D) L i) (viva L Y.x)
    (fun a ha => (caminoDeRama Y).pesos a (mem_filter.mp ha).1),
    ReinasCorrespondencia.jetConstante 1 1] at hs
  rw [← sum_filter]
  simpa only [segundo,dx,pendiente,ramaFila] using hs

/-- La entrada de Gram es cero o el peso de un único átomo. -/
theorem gram (n : ℕ) (x : Finset ℕ → ℂ → ℂ) (i j : ReinasExtraccion.Linea)
    (a : Finset ℕ) :
    jet (columnasGram (columna n) x i j a) 2 =
      deriv (columnasGram (columna n) (pendiente x) i j a) 0 := by
  have cero : deriv (fun _ : ℂ => (0:ℂ)) 0 = 0 := (hasDerivAt_const _ _).deriv
  have he (y : Finset ℕ → ℂ → ℂ) :
      columnasGram (columna n) y i j a =
        (fun z => if i = j then 0 else columna n a i * y a z * columna n a j) := rfl
  rw [he,he]
  unfold ReinasMetas.Exterior.columna
  by_cases hij : i = j
  · simp [hij,jetNulo,cero]
  by_cases hi : i ∈ soporte n a
  · by_cases hj : j ∈ soporte n a
    · simpa [hij,hi,hj,pendiente] using segundo (x a)
    · simp [hij,hi,hj,jetNulo,cero]
  · simp [hij,hi,jetNulo,cero]

/-- Se conserva la normalización del jet, incluido el factor externo u²/2. -/
theorem margenes (Y : DatosRama n s J p b B K r D L R C w) (u : ℝ) :
    (∑ i ∈ soporte n L, ∑ j ∈ soporte n L, ∑ a ∈ fibrasFila (catalogo n D) L,
      (dTorres (soporte n R) (soporte n C) (s:ℝ) i j : ℂ) *
      (((u:ℂ)^2/2) * jet (columnasGram (columna n) (viva L Y.x) j i a) 2)) = 0 := by
  simp_rw [gram,← Complex.ofReal_pow]
  unfold soporte
  rw [sum_image (inyectivo n).injOn]
  refine sum_eq_zero fun i hi => ?_
  rw [sum_image (inyectivo n).injOn]
  change Axial.parte n L i (dTorres (soporte n R) (soporte n C) (s:ℝ) (nombre n i))
    (fibrasFila (catalogo n D) L) (pendiente (viva L Y.x)) (u^2) = 0
  by_cases hr : i ∈ R
  · have he : dTorres (soporte n R) (soporte n C) (s:ℝ) (nombre n i) =
        filaT (soporte n R) (soporte n C) (s:ℝ) := by
      funext j
      simp [dTorres,ReinasMetas.Exterior.pertenece,hr]
    rw [he]
    exact Axial.axial hr Y.H.cols Y.H.separa Y.H.ejes (conserva Y hi) n (u^2) s
  by_cases hc : i ∈ C
  · have he : dTorres (soporte n R) (soporte n C) (s:ℝ) (nombre n i) =
        filaT (soporte n C) (soporte n R) (s:ℝ) := by
      funext j
      simp [dTorres,ReinasMetas.Exterior.pertenece,hr,hc]
    rw [he]
    refine Axial.axial hc Y.H.filas Y.H.separa.symm ?_ (conserva Y hi) n (u^2) s
    intro a ha
    obtain ⟨heq,hle⟩ := Y.H.ejes a ha
    exact ⟨heq.symm,heq ▸ hle⟩
  simp [Axial.parte,dTorres,ReinasMetas.Exterior.pertenece,hr,hc]

end
end ReinasEmpareja.Segunda
