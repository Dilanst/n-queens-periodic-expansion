import ReinasRamas.Torres
import ReinasRamas.Contracciones
import ReinasRamas.Normaliza

/-! Ensamblaje de la acción calibrada y las contracciones físicas
en el extremo común de la familia. -/
namespace ReinasRamas.Extremos
open Finset Filter Topology ReinasFirmada ReinasMetas.Exterior ReinasRefina
open ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasDiscos ReinasFibras.Tubo ReinasConjunto ReinasFila.Fisico
open ReinasTrayecto hiding soporte accion valor
open ReinasComponentes ReinasUnica
open ReinasCoste (Tablero Diagrama Puerto Fam)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 1600

variable {n s t j p J s₀ : ℕ} {L R C D : Finset ℕ} {b B K r A : ℝ}
  {w : Finset ℕ → ℂ → ℂ} {Y : DatosRama n s J p b B K r D L R C (via n s₀ D)}


theorem contraccionCero (Y : DatosRama n s J p b B K r D L R C w)
    (hr : R = ejesF n L) (hc : C = ejesC n L) (G : Diagrama) (hv : G.Valido) :
    contraccionZ (T:=tablero n s L) G (sitios Y) (aristas Y) 0 =
      (ReinasCoste.valor (torresLazos s) G : ℂ) := by
  subst R
  subst C
  have H : Plano (cambia (tablero n s L) (fun _ _ => 0) (campoCero n s L)) s := by
    refine ⟨fun _ _ => rfl,rfl,cuentaVivas Y.H,?_⟩
    intro l k hl hk
    change campoCero n s L l k = campoTorres s l k
    unfold campoCero
    exact if_pos ⟨(vivaEnTablero (n:=n) (s:=s) (L:=L) l).mp hl,
      (vivaEnTablero (n:=n) (s:=s) (L:=L) k).mp hk⟩
  have he (F i k) : sitios Y F i k 0 = ((0:ℝ):ℂ) := by simp [sitios]
  have hu := contraccionReal (T:=tablero n s L) (z:=0) (a:=sitios Y) (d:=aristas Y)
    (fun _ _ => 0) (campoCero n s L) he (aristasCero Y rfl rfl) G
  rw [valorPlano H (torresPlano s) hv] at hu
  exact hu

/-- En las contracciones evaluadas se sustituyen tanto las masas como
el campo. El tablero mayorante conserva las líneas y la escala. -/
theorem eliminaTecho (T : Tablero) (K : ℝ) (a : SitiosZ T) (d : AristasZ) (z : ℂ)
    (x : Fin T.n → Fin T.n → ℝ) (f : Linea → Linea → ℝ)
    (ha : ∀ F i k, a F i k z = (x i k : ℂ)) (hd : ∀ i k, d i k z = (f i k : ℂ))
    (G : Diagrama) :
    contraccionZ (T:=techoTablero T K) G a d z = contraccionZ (T:=T) G a d z := by
  have ht : cambia (techoTablero T K) x f = cambia T x f := rfl
  have hu := contraccionReal (T:=techoTablero T K) (z:=z) (a:=a) (d:=d) x f ha hd G
  rw [ht] at hu
  exact hu.trans (contraccionReal (T:=T) (z:=z) (a:=a) (d:=d) x f ha hd G).symm

theorem lazosFisicos (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (hr : R = ejesF n L) (hc : C = ejesC n L) :
    lazos Y 1 = (sumaReal J n s L : ℂ) := by
  refine centraContracciones (Y:=Y) ?_ ?_
  · intro G _
    have he := eliminaTecho (tablero n s L) K (sitios Y) (aristas Y) 1
      (fun i k : Fin n => if ReinasMascara.cuatro i k ⊆ L then
        masaPoisson n L (ReinasMascara.cuatro i k) else 0)
      (campoMascara n L (masaPoisson n L)) (sitiosFinal h hw hL) (aristasFinal h hw hL hr hc) G
    exact he.trans (contraccionFinal h hw hL hr hc G)
  · intro G hv
    have he := eliminaTecho (tablero n s L) K (sitios Y) (aristas Y) 0
      (fun _ _ => 0) (campoCero n s L) (fun _ _ _ => by simp [sitios]) (aristasCero Y hr hc) G
    exact he.trans (contraccionCero Y hr hc G hv)

theorem puntoFisico (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (hr : R = ejesF n L) (hc : C = ejesC n L)
    {u : ℕ → ℝ} (hu : ∀ a ∈ atomos n D, masaPoisson n D a = Real.exp (∑ i ∈ a, u i)) :
    punto Y = (potencialMascara Λlazos J n L s : ℂ) + ((∑ i ∈ L, u i : ℝ) : ℂ) := by
  have he : (ReinasTrayecto.valor n L + baseTorres s - Real.log (detPoisson n L / 2) / 2)
      + sumaReal J n s L = potencialMascara Λlazos J n L s := by
    unfold sumaReal potencialMascara
    rw [← add_assoc,neg_mul,← sub_eq_add_neg] <;> rfl
  rw [normaliza h hw hL hr hc hu,lazosFisicos h hw hL hr hc,← Complex.ofReal_add,he]

variable {Z : MotoresFila n (n-t) j J p b B K r L}

theorem inicio (hw : PesosFila n (n-t) L B) (h : Listo Z.padre A) :
    punto Z.padre = (potencialMascara Λlazos J n L (n-t) : ℂ) + (promedioLog n L : ℂ) := by
  obtain ⟨u,hu⟩ := hw.dual
  rw [dualLog hw hu]
  exact puntoFisico h hw (Subset.refl L) rfl rfl hu

theorem finales (hw : PesosFila n (n-t) L B)
    (h : ∀ d, ∀ hd : d ∈ opciones n L j, Listo (Z.hija d hd) A) :
    ∀ d, ∀ hd : d ∈ opciones n L j, d ∈ atomos n L →
      punto (Z.hija d hd) = (potencialMascara Λlazos J n (L \ d) (n-(t+1)) : ℂ) +
        ((promedioLog n L - Real.log (masaPoisson n L d) : ℝ) : ℂ) := by
  intro d hd ha
  obtain ⟨u,hu⟩ := hw.dual
  rw [puntoFisico (h d hd) hw sdiff_subset (filasHija n L d) (columnasHija n L d) hu,
    Nat.sub_sub,dualLog hw hu,hu d ha,Real.log_exp,← sum_sdiff (f:=u) (memAtomo.mp ha).1,
    add_sub_cancel_right]


end
end ReinasRamas.Extremos
