import ReinasFibras

namespace ReinasRamas.Primera
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes ReinasDiscos
open ReinasCoste (Diagrama Tablero Puerto sumasFinitas)
open ReinasFibras.Insercion ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2600

variable {T : Tablero} {X : Campos T} {D : Diagrama} {s : ℕ} {K : ℝ}

theorem rangoUno (h : D.q ≤ 1) : D.rango = 0 := by
  have hh : Submodule.span ℝ D.Ecu = ⊥ := by
    apply bot_unique
    rw [Submodule.span_le]
    rintro _ ⟨F,i,j,_,rfl⟩
    have he : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    change ReinasCoste.ecu D F i j ∈ (⊥ : Submodule ℝ (D.Coord → ℝ))
    rw [he,Submodule.mem_bot]
    funext a
    simp [ReinasCoste.ecu]
  simp [Diagrama.rango,hh]

/-- Una sola inserción no puede alimentar una red conexa sin marca
    de grado auxiliar cero. El argumento es anterior a la suma de pesos. -/
theorem sinRed (A : Ficha D) (hv : D.Valido) (hc : D.Conexo)
    (hm : D.marca = none) (ha : gradoSitios A = 1) (hg : gradoAuxiliar A = 0) : False := by
  obtain ⟨h₁,_,h₂⟩ := puenteGrados A
  have h₃ := (gradoSinTruncar A hv).2.2
  have h₄ : D.q + D.k ≤ 1 := by omega
  have h₅ := (ReinasCoste.costeCeroFinal D hv hc).1
  have h₆ := rangoUno (D:=D) (by omega)
  have h₇ : D.xb = 0 := by simp [Diagrama.xb,hm]
  rw [Diagrama.coste] at h₅
  have he : D.q = 0 := by omega
  have hf : D.f = D.m := by simp [Diagrama.f,he]
  have hk : D.m ≠ 0 := by
    intro hn
    have hz : D.Puertos = ∅ := by
      simp [Diagrama.Puertos,Diagrama.puertosSitio,Diagrama.puertosNudo,
        Diagrama.puertosMarca,he,hn,hm]
    exact hc.1.ne_empty hz
  have hz : D.coste = 0 := by unfold Diagrama.coste; omega
  obtain ⟨F,_,hF⟩ := (ReinasCoste.costeCeroFinal D hv hc).2.1 hz
  rw [hF] at he
  exact (show (2:ℕ) ≠ 0 by decide) he

theorem sinRedes (L : Etiquetas X) (j : ℕ) :
    redes X (grados (fichasRed L)) (sumasFinitas j T).1.choose 1 0 = 0 := by
  unfold redes
  refine sum_eq_zero fun D hd => ?_
  obtain ⟨hv,hc,hm,_⟩ := ((sumasFinitas j T).1.choose_spec.1 D).mp hd
  unfold porGrados
  refine sum_eq_zero fun i hi => ?_
  have h : (gradoSitios (fichasRed L D i), gradoAuxiliar (fichasRed L D i)) = (1,0) :=
    (mem_filter.mp hi).2
  exact (sinRed _ hv hc hm (Prod.mk.inj h).1 (Prod.mk.inj h).2).elim

theorem lineal (M : Motor s K) (l : ℕ) :
    lee (serieU M l) 1 0 = M.ciclos 1 0 := by
  simp [serieU,leeDilata,ReinasUnica.tot,leeFin,leeDos,ordenes,
    sinMarca,sinRedes]

/-- El paquete de grado auxiliar cero usa sólo el tramo identidad.
    En longitud cero su traza lee exclusivamente la diagonal de H. -/
theorem trazaCorta {ι : Type} (S A E : Finset ReinasExtraccion.Linea)
    (t ρ : ℝ) (N : ℕ) (I : Finset ι)
    (Y : ReinasExtraccion.Linea → ReinasExtraccion.Linea → ι → ℂ → ℂ)
    (hy : ∀ i a, Y i i a = fun _ => 0) :
    ciclosTraza S (tramosTorres A E t)
      (show GradosH (hPaq ρ N I Y) from fun _ _ q => q.1) N 1 0 = 0 := by
  unfold ciclosTraza porGrados
  refine sum_eq_zero fun x hx => ?_
  have ha := (mem_filter.mp hx).2
  obtain ⟨l,i,j,u,v⟩ := x
  let β := tramosTorres A E t
  let δ : GradosH (hPaq ρ N I Y) := fun _ _ q => q.1
  have hl : l = 0 := by
    have hh : longitud (leeCamino S β δ l i j u) + 1 +
        (leeCamino S β δ l i j u).sitios.sum + δ j i v = 1 := (Prod.mk.inj ha).1
    rw [longitudCamino] at hh
    omega
  subst l
  have hg : ((range (longitud (leeCamino S β δ 0 i j u) + 1)).filter
      fun k => (leeCamino S β δ 0 i j u).usaCampo k = true).card = 0 := (Prod.mk.inj ha).2
  have hu : u.1 = 0 := by
    by_contra hn
    have hq : β i j u = true := by simp [β,tramosTorres,hn]
    have hn' : 0 ∈ (range (longitud (leeCamino S β δ 0 i j u) + 1)).filter
        fun k => (leeCamino S β δ 0 i j u).usaCampo k = true :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),hq⟩
    rw [card_eq_zero.mp hg] at hn'
    simp at hn'
  change ((-1:ℂ)^(0+1)/(2*(((0:ℕ):ℂ)+1))) * ((pTorres A E t i j).peso u * (hPaq ρ N I Y j i).peso v) = (0:ℂ)
  by_cases he : i = j
  · subst j
    simp [hPaq,jetsPaq,escalon,hy,jetNulo]
  · have hu' : (pTorres A E t i j).peso u = 0 := by
      obtain ⟨a,u⟩ := u
      change a = 0 at hu
      subst a
      simp [pTorres,unePaq,atomoPaq,he]
    rw [hu',zero_mul,mul_zero]

theorem sinPrimera (M : Motor s K) (b : Serie2) (h : ∀ i, b 1 i = 0)
    (hc : M.ciclos 1 0 = 0) : LocalU M (fondoW b) 0 0 := by
  rw [unaInsercion M h,lineal,hc]

end
end ReinasRamas.Primera

namespace ReinasRamas.Balance
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}



variable {γ A : ℝ}


def motor (A₀ : DatosRama n s J p b B K r D L R C w) : Motor s K :=
    let U := catalogo n D
    let N := ordenInsercion J n
    let T := tablero n s L
    let A := soporte n R
    let E := soporte n C
    let I := fibrasFila U L
    let y := viva L A₀.x
    let X := sitio (n:=n) U L y
    let ht₀ : 1 ≤ T.s := by change 1 ≤ (s:ℝ); exact_mod_cast (show 1 ≤ s from A₀.hs)
    let ha : (A.card:ℝ) = T.s := by change ((soporte n R).card:ℝ) = s; rw [cardinal,A₀.H.nr]
    let he : (E.card:ℝ) = T.s := by change ((soporte n C).card:ℝ) = s; rw [cardinal,A₀.H.nc]
    desdeCampos T (s:=s) rfl ht₀ A₀.hn (pocasLineas n A₀.ht) A₀.hk
      (separadas n A₀.H.separa) ha.le he.le A₀.h.radio A₀.e.positiva.le A₀.e.radio
      (mul_nonneg (zero_le_one.trans A₀.hk) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) A₀.h.cota))
      A₀.e.baja A₀.e.alta
      I (columnasGram (columna n) y)
      (incidencias A₀.hs A₀.hk A₀.ht (Subset.refl U) (bordeVivo A₀.h))
      (univ : Finset Unit) X (regularSitio (bordeVivo A₀.h)) (cotaSitio A₀.hk (bordeVivo A₀.h)) N

def pares (Y : DatosRama n s J p b B K r D L R C w) : Serie2 :=
  conflictos (catalogo n D) L R (viva L Y.x)
    (accion (catalogo n D) (viva L Y.x)) r

theorem origen (Y : DatosRama n s J p b B K r D L R C w) :
    fondoW (pares Y) 0 0 = 1 := by
  unfold pares
  rw [← tablaDirecta Y.H (caminoDeRama Y) r]
  exact arranque Y.H (caminoDeRama Y) r

theorem diagonal (Y : DatosRama n s J p b B K r D L R C w) :
    (motor Y).ciclos 1 0 = 0 := by
  exact Primera.trazaCorta (soporte n L) (soporte n R) (soporte n C) (s:ℝ)
    (2*r) (ordenInsercion J n) (fibrasFila (catalogo n D) L)
    (columnasGram (columna n) (viva L Y.x)) (by intro i a; funext z; simp [columnasGram])

/-- Restos sin el grado cero de la primera inserción. En grado uno
    se separan las lecturas cortas del resto de la recurrencia. -/
structure Prueba (M : Motor s K) (β : Serie2) (N G : ℕ) : Prop where
  libre : ∀ a < N, ∀ g ≤ G, g ≠ 1 → 0 < a+g → LocalU M (fondoW β) a g
  uno : 1 ≤ G → 1 ≤ N →
    lee (serieU M 4) 1 1 = 0 ∧ lee (serieV M 4) 1 1 = 0
  dos : 1 ≤ G → 2 ≤ N →
    lee (serieU M 5) 2 1 = β 2 1 / 2 + 2*β 2 2 ∧
    lee (serieV M 5) 2 1 = -(β 2 1 / 2 + β 2 2)
  mas : 1 ≤ G → ∀ a < N, 2 ≤ a →
    LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 = blancoMarca (transformada β) (a+1)
  marcada : ∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW β) (marcaWick β) a g

theorem equivalencia {N G : ℕ} (M : Motor s K) {β : Serie2} (h0 : fondoW β 0 0 = 1)
    (h1 : ∀ i, β 1 i = 0) (hc : M.ciclos 1 0 = 0) :
    Prueba M β N G ↔ PendientePositivo M β N G := by
  constructor
  · intro H
    have hw (hg : 1 ≤ G) (a : ℕ) (ha : a < N) :
        LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 =
          blancoMarca (transformada β) (a+1) := by
      match a with
      | 0 => exact (primeraLectura M h1).mpr (H.uno hg ha)
      | 1 => exact (segundaLectura M h0 h1).mpr (H.dos hg ha)
      | a+2 => exact H.mas hg _ ha (by omega)
    refine ⟨?_,fun hg a ha => (hw hg a ha).1,?_,H.marcada⟩
    · intro a ha g hg hne
      by_cases h : 0 < a+g
      · exact H.libre a ha g hg hne h
      have hz : a = 0 := by omega
      have hh : g = 0 := by omega
      subst a g
      exact Primera.sinPrimera M β h1 hc
    · intro hg a ha
      obtain ⟨hl,hu⟩ := mem_Icc.mp ha
      cases a with
      | zero => omega
      | succ a => exact (hw hg a hu).2
  · rintro ⟨u,v,b',w'⟩
    refine ⟨fun a ha g hg hne _ => u a ha g hg hne,?_,?_,?_,w'⟩
    · intro hg hn
      exact (primeraLectura M h1).mp ⟨v hg 0 hn,b' hg 1 (mem_Icc.mpr ⟨le_rfl,hn⟩)⟩
    · intro hg hn
      exact (segundaLectura M h0 h1).mp ⟨v hg 1 hn,b' hg 2 (mem_Icc.mpr ⟨by decide,hn⟩)⟩
    · intro hg a ha _
      exact ⟨v hg a ha,b' hg (a+1) (mem_Icc.mpr ⟨by omega,ha⟩)⟩

def Local (Y : DatosRama n s J p b B K r D L R C w) :=
  Prueba (motor Y) (pares Y) (ordenInsercion J n) (gradoAux (ordenInsercion J n) J)

theorem localIff (Y : DatosRama n s J p b B K r D L R C w) :
    Local Y ↔ ∃ f, Positiva Y f := by
  unfold Local
  rw [equivalencia _ (origen Y) (fun _ => rfl) (diagonal Y)]
  have he := ramaPorPares Y (motor Y) (ordenInsercion J n) (gradoAux (ordenInsercion J n) J)
  exact ⟨fun h => ⟨_,he.mpr h,Filter.EventuallyEq.rfl⟩,fun ⟨_,h⟩ => he.mp h.1⟩

end
end ReinasRamas.Balance

