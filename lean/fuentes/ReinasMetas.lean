import ReinasMetas.Traspaso
import ReinasMetas.Empalme
import ReinasMetas.Enlace
import ReinasMetas.MallaPerfil
import ReinasMetas.Catalogo
import ReinasMetas.ExteriorBorde
import ReinasMetas.HojasDisco

namespace ReinasMetas
open Filter Topology Finset ReinasFila.Fisico ReinasPaso ReinasTasas ReinasDiscos
open ReinasCorrespondencia ReinasExtraccion ReinasUnica ReinasComponentes ReinasRecorte ReinasInserta
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 2400

namespace Ejes
open ReinasMetas.Exterior
open ReinasMetas.Puertos (lineas)
open ReinasCoste (Fam)
theorem sector (n s : ℕ) (L : Finset ℕ) (F : Fam) :
    lineas (tablero n s L) F =
      soporte n (L.filter (fun k => (nombre n k).1 = F)) := by
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    change j ∈ ((soporte n L).filter (fun u => u.1 = F)).image Prod.snd at hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    obtain ⟨hu,hf⟩ := mem_filter.mp hu
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,hf⟩,by rw [← hf]⟩
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨hk,hf⟩ := mem_filter.mp hk
    refine mem_image.mpr ⟨(nombre n k).2,?_,by rw [← hf]⟩
    exact mem_image.mpr ⟨nombre n k,mem_filter.mpr ⟨(pertenece n k L).mpr hk,hf⟩,rfl⟩

theorem fisicos (n s : ℕ) (L : Finset ℕ) :
    soporte n (ReinasCorrespondencia.filas n L) = lineas (tablero n s L) .R ∧
    soporte n (ReinasCorrespondencia.columnas n L) = lineas (tablero n s L) .C := by
  simp only [sector]
  constructor
  · apply congrArg (soporte n)
    ext i
    rw [enFilas,mem_filter]
    have e : (nombre n i).1 = .R ↔ i < n := by
      unfold nombre
      split_ifs <;> simp <;> omega
    rw [e]
  · apply congrArg (soporte n)
    ext i
    rw [enColumnas,mem_filter]
    have e : (nombre n i).1 = .C ↔ n ≤ i ∧ i < 2*n := by
      unfold nombre
      split_ifs <;> simp <;> omega
    rw [e]



open ReinasOperador
variable {U : Atomos} {L R C D : Finset ℕ} {s n : ℕ}
  {ρ B K : ℝ} {x w : Finset ℕ → ℂ → ℂ}

/-- Se retira el coeficiente sin nombres del cotejo, tanto en el
    padre como en cada hija que use las dos familias físicas. -/
theorem realizaReducida {J : ℕ} {r b : ℝ} {v : ℕ → ℂ → ℂ}
    (hs : 0 < s) (hb : b*(n:ℝ) ≤ s) (hor : ordenInsercion J n ≤ s)
    (hk : 1 ≤ K) (hn : (n:ℝ) ≤ K*s) (ht : (L.card:ℝ) ≤ K*s)
    (hc : U ⊆ catalogo n D) (H : FondoAxial U L R C s)
    (hf : R = ReinasCorrespondencia.filas n L) (hg : C = ReinasCorrespondencia.columnas n L)
    (ho : OrigenPlano U L R C s x)
    (hv : ∀ i ∈ L, AnalyticAt ℂ (v i) 0) (hcal : Calibre U L w x v)
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), Margen U L x z)
    (h : Borde U L x s ρ B) (hr : 0 ≤ r) (hp : 2*r/ρ ≤ 1/2)
    (hu : 2*(2*(2*r/ρ)*(K*(2*B))) ≤ 1/2)
    (hk' : 1 + 8*(2*(2*r/ρ)*(K*(2*B))) ≤ K)
    (hd : 32*r*baseDisco ρ (K*(B + K*(2*B))) ≤ 1) :
    let N := ordenInsercion J n
    let T := tablero n s L
    let S := soporte n L
    let A := soporte n R
    let E := soporte n C
    let I := fibrasFila U L
    let y := viva L x
    let X := sitio (n:=n) U L y
    let ht₀ : 1 ≤ T.s := by change 1 ≤ (s:ℝ); exact_mod_cast (show 1 ≤ s from hs)
    let ha : (A.card:ℝ) = T.s := by change ((soporte n R).card:ℝ) = s; rw [cardinal,H.nr]
    let he : (E.card:ℝ) = T.s := by change ((soporte n C).card:ℝ) = s; rw [cardinal,H.nc]
    let M := desdeCampos T (s:=s) rfl ht₀ hn (pocasLineas n ht) hk
      (separadas n H.separa) ha.le he.le h.radio hr hp
      (mul_nonneg (zero_le_one.trans hk) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.cota)) hu hk'
      I (columnasGram (columna n) y) (incidencias hs hk ht hc (bordeVivo h))
      (univ : Finset Unit) X (regularSitio (bordeVivo h)) (cotaSitio hk (bordeVivo h)) N
    let a : SitiosZ M.T := fun F i j z => ∑ u : Unit, (X F i j u z - X F i j u 0)
    let W := gramCorregida S A E T.s I (columna n) y
    let d : AristasZ := fun i j z => extiendeCero S (1 - (W z)⁻¹ + proyeccion S A E T.s) i j
    let c : ℂ → ℂ := fun z => -Complex.log ((W z).det / 2) / 2
    ReinasMetas.Puertos.PendientePositivo M (bruta U L y (accion U y) (cuentaFila R) r) N (gradoAux N J) →
    Realiza U L w (fun z => potencialZ s J (accion U y) c a d z - sumaCampo L v z) r b K J n := by
  intro N T S A E I y X ht₀ ha he M a W d c hpe
  have eR : A = lineas T .R := (congrArg (soporte n) hf).trans (fisicos n s L).1
  have eC : E = lineas T .C := (congrArg (soporte n) hg).trans (fisicos n s L).2
  have ca : ((T.lineas .R).card:ℝ) = T.s := by rw [← ReinasMetas.Puertos.cant,← eR,ha]
  have cb : ((T.lineas .C).card:ℝ) = T.s := by rw [← ReinasMetas.Puertos.cant,← eC,he]
  have base : lee (serieV M 3) 0 1 = 3/8 :=
    ReinasMetas.Puertos.desdeCamposInicial T (s:=s) rfl ht₀ hn (pocasLineas n ht) hk
      (separadas n H.separa) ha.le he.le h.radio hr hp
      (mul_nonneg (zero_le_one.trans hk) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.cota)) hu hk'
      I (columnasGram (columna n) y) (incidencias hs hk ht hc (bordeVivo h))
      (univ : Finset Unit) X (regularSitio (bordeVivo h)) (cotaSitio hk (bordeVivo h)) N eR eC ca cb
  exact realizaFisica hs hb hor hk hn ht hc H ho hv hcal hm h hr hp hu hk' hd
    ((ReinasMetas.Puertos.recortaMarca M _ _ _ base).mpr hpe)

end Ejes

/-- Se fijan las tasas con los cortes tres y dos. En la malla queda una
    sola combinación, que conserva el signo y la normalización original. -/
theorem exactoExterior (hf : FilaCuarta 3) (hl : LlegaTres 2) (a b : ℝ) :
    ConcluyeDos predictorFis (primero a) (segundo b) ↔
      Tendsto (Malla.juntaExterior a) atTop (𝓝 b) :=
  (c2ConjuntoIff hf hl a b).trans (Malla.exteriorIff a b)

theorem c2FisicoIff (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ ∃ a b : ℝ, Tendsto (Malla.juntaExterior a) atTop (𝓝 b) :=
  (metaIff hf hl).trans (exists_congr fun a => exists_congr fun b => Malla.exteriorIff a b)


theorem c2SinPendiente (hf : FilaCuarta 3) (hl : LlegaTres 2) (b : ℝ) :
    (∃ x, ConcluyeDos predictorFis x (segundo b)) ↔
      Empalme.Defecto (Malla.juntaExterior 0) b := by
  rw [Empalme.empalmeIff b]
  constructor
  · rintro ⟨x,h⟩
    let a := x - ReinasPuente.salto 1 - desplaza.choose - costeLocal
    refine ⟨a,(exactoExterior hf hl a b).mp ?_⟩
    rwa [show primero a = x by unfold primero a;ring]
  · rintro ⟨a,h⟩
    exact ⟨_,(exactoExterior hf hl a b).mpr h⟩

theorem metaSinPendiente (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ ∃ b, Empalme.Defecto (Malla.juntaExterior 0) b := by
  rw [c2FisicoIff hf hl, exists_comm]
  exact exists_congr fun b => (Empalme.empalmeIff b).symm

end
end ReinasMetas
