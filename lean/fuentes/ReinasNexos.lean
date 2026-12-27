import ReinasNexos.Corte
import ReinasNexos.Extiende
import ReinasNexos.DosGrupos
import ReinasNexos.Tercera
import ReinasNexos.Catalogo
import ReinasNexos.Resta
import ReinasNexos.Doble
import ReinasNexos.Mezcla

import ReinasNexos.Hiper
import ReinasNexos.Palabras

namespace ReinasNexos.Presion
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open Oblicuas (legal libre)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800


open Local (Sitio Cotas)
open Mezcla
variable {s : ℕ} {A U : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
    {M : Fin s → Fin s → ℝ} {P v : Finset (Sitio s) → ℝ}
    {K C α ζ a L : ℝ}

def enlaces (H : Finset (Finset (Sitio s))) := H.powerset.filter (fun I => 2 ≤ I.card)

def peso (P : Finset (Sitio s) → ℝ) (I : Finset (Finset (Sitio s))) :=
  diferenciaActiva (fun J : Finset (Finset (Sitio s)) => Real.log (P (J.biUnion id))) I

def redesConexas (H : Finset (Finset (Sitio s))) :=
  (enlaces H).powerset.filter fun S => Bosque.conexa (Hiper.comun id S) H

def red (P : Finset (Sitio s) → ℝ) (H : Finset (Finset (Sitio s))) :=
  ∑ S ∈ redesConexas H, ∏ I ∈ S, (Real.exp (peso P I)-1)

/-- Aquí la identificación conexa y la suma de diferencias de logaritmos
son entradas explícitas. El paso al precio factorial es la conclusión. -/
def Fisica (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (M : Fin s → Fin s → ℝ) (P : Finset (Sitio s) → ℝ) (ζ a L : ℝ) :=
  ∀ v, Representa A D M v → ∀ U ∈ Radio.cortas A ζ, residual D U →
    ∀ H ⊆ Bosque.piezas D A, 3 ≤ H.card → H.biUnion id = U → Familias.Separadas D H →
      (∀ J ⊆ H, 0 < P (J.biUnion id)) ∧
      v U = diferenciaActiva (legal D) U * (∏ V ∈ H, P V) * red P H ∧
      (∑ I ∈ enlaces H, |peso P I| * ((s:ℝ)/(L*U.card))^(I.card-1)) ≤ a*U.card

theorem puntual (h : Cotas A D M P C K α) (hk : 0 < K)
    (hl : 0 < L) (hz : L*ζ ≤ 1) (hf : Fisica A D M P ζ a L) :
    Tercera.DesdeTres A D M ζ (Polimeros.escala K 1 * Real.exp (a+1)) L := by
  intro v hv U hu hr H hh hn he hsep
  obtain ⟨_,hv',hw⟩ := hf v hv U hu hr H hh hn he hsep
  have ht : 0 < Polimeros.escala K 1 := by unfold Polimeros.escala; positivity
  have hh' : 0 < U.card := lt_of_lt_of_le (by decide : 0 < 4) hr.2.2.2
  have hs : L*U.card ≤ (s:ℝ) := by
    apply (mul_le_mul_of_nonneg_left (mem_filter.mp hu).2.le hl.le).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hz
  have hd : H.toSet.PairwiseDisjoint id := by
    intro V hV W hW hvw
    exact Finset.disjoint_left.mpr fun i hi hj => (hsep V hV W hW hvw i hi i hj).1 rfl
  have hsum : (∑ V ∈ H, V.card) = U.card := by rw [← he]; exact (card_biUnion hd).symm
  have hb : |∏ V ∈ H, P V| ≤ (K/s)^U.card := by
    rw [Finset.abs_prod,← hsum,← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _ => abs_nonneg _) (fun V _ => h.todas V)
  have hmass : |Cola.cargo v U| ≤ (Polimeros.escala K 1/s)^U.card * |red P H| := by
    rw [abs_of_nonneg (Cola.noNeg v U)]
    unfold Cola.cargo
    rw [hv',abs_mul,abs_mul,← mul_assoc,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (Oblicuas.cota D U) (by positivity))
      hb (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_pow,← mul_pow]
    apply le_of_eq
    congr 1
    unfold Polimeros.escala
    ring
  have hc := Hiper.precio (H:=H) (I:=id) (Γ:=enlaces H) (A:=redesConexas H)
    (W:=peso P) (C:=a) ht hl hh' hs hw (filter_subset _ _)
    (fun _ hx => (mem_filter.mp hx).2) hmass
  rwa [abs_of_nonneg (Cola.noNeg v U)] at hc

end
end ReinasNexos.Presion

namespace ReinasNexos.Flujo
open Finset Filter ReinasExtraccion ReinasEmpareja
open Local (Sitio Cotas)
open ReinasDiscos.Ancla (Clase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

def Dos {s : ℕ} (P : Finset (Sitio s) → ℝ) (Y X : ℝ) : Prop :=
  ∀ {V W : Finset (Sitio s)}, Disjoint V W → ejesLibres (V ∪ W) →
    |P (V ∪ W) - P V * P W| ≤ Y/s * (X/s)^(V ∪ W).card

/-- La cota de los dos grupos no depende del tamaño de sus soportes. -/
theorem uniforme {C ρ K : ℝ} (hc : 1 ≤ C) (hr : ρ < 1) (hk : 0 < K) :
    ∃ Y X : ℝ, 0 < Y ∧ 0 < X ∧ ∀ᶠ s : ℕ in atTop,
      ∀ {M : Fin s → Fin s → ℝ} {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
        {P : Finset (Sitio s) → ℝ} {α : ℝ}, Clase M C ρ →
        (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) →
        Cotas A D M P C K α → Dos P Y X := by
  obtain ⟨B,hb,hh⟩ := Poisson.uniforme C hr
  have hc' := zero_lt_one.trans_le hc
  let L := Realimenta.escala B C
  have hL : 0 < L := by unfold L Realimenta.escala; positivity
  refine ⟨2*L,4*(K+C),by positivity,by positivity,Eventually.of_forall ?_⟩
  intro s M A D P α h hf hg hcot
  obtain ⟨G,he,hz,hb'⟩ := hh h hf hg
  have hm := Intercambia.cota he hz hb'
  have hs := Prescribe.tam h
  have ht : ∀ i j, |M i j| ≤ C/s := fun i j => by
    rw [abs_of_nonneg (h.entrada i j).1]; exact Prescribe.entrada h _ _
  intro U V hd hejes
  have hL' : 0 < 2*L := by positivity
  refine DosGrupos.covarianza hcot hs hk hc' hL' ht ?_ hd hejes
  apply Extiende.paso hcot hs hk hc' hL ht
  intro T i j hT hi hj
  rw [hcot.ley]
  exact Realimenta.corta h hf hi hj hT hc' hb he hb' hm

end
end ReinasNexos.Flujo

namespace ReinasNexos.Empalme
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Activacion Ramas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000

variable {lam : ℝ} {n t d p J s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {η ρ V B C K α : ℝ}


/-- Separa la actividad física de grupos disjuntos y la comparación
analítica de las ramas. Se recibe la matriz ya construida. -/
def Entradas (C σ ζ t₀ L₀ : ℝ) (a : ReinasFibras.Hoja.Escala lam) (d J p : ℕ) (η ρ : ℝ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let c := ReinasEmpareja.Llegada.origen u v M
    Tercera.DesdeTres A D M ζ t₀ L₀ ∧
    ∃ (F : Finset (Fin (n-t)) → ℂ → ℂ) (B : ℝ),
    V = c + (F univ 1).re ∧ ρ^2 ≤ 4/3 ∧ 0 ≤ B ∧
    ζ*((n-t:ℕ):ℝ)/4+1 + 24*B ≤ caja (comun a J)*(n:ℝ)^2 ∧
    (∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ B) ∧
    GermenComun F ∧
    (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = Campo.masa A D Y ∧ T L = c + (F Y 1).re ∧
      Ramas a d n J p U w T L Y.card)

def B6 : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ ζ t₀ L₀ α₀ : ℝ,
    0 < ζ ∧ 0 < t₀ ∧ 0 < L₀ ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Entradas C σ ζ t₀ L₀ a d J p η R π (parada b n) z (P J m b ρ π (parada b n) z)

theorem alUmbral (h : B6) : Umbral.B6 := by
  intro _M _hM
  obtain ⟨C,σ,u,hC,hσ,hu,hbase⟩ := ReinasNexos.Escala.fisica
  obtain ⟨ζ,t₀,L₀,u',hζ,ht,hL,hu',ha⟩ := h C σ hC hσ
  obtain ⟨L,hmar⟩ := Prescribe.existeMargen C hσ
  obtain ⟨K,hK,hun⟩ := Prescribe.uniforme hC hσ
  obtain ⟨Y,X,hY,hX,hcov⟩ := Flujo.uniforme hC hσ hK
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hun.and hcov).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*(L:ℝ)*(L+2)*C^2)))
  obtain ⟨u₁,hu₁,hp⟩ := Mezcla.umbral hK hζ
  have ht' : 0 < max (4*Real.exp 1*X) t₀ := ht.trans_le (le_max_right _ _)
  have hL' : 0 < max Y L₀ := hL.trans_le (le_max_right _ _)
  obtain ⟨u₂,hu₂,hq⟩ := Mezcla.radioF ht' hL' hζ
  refine ⟨C,σ,ζ,min (min u u') (min u₁ u₂),hC,hσ,hζ,
    lt_min (lt_min hu hu') (lt_min hu₁ hu₂),?_⟩
  intro α hα huv b hb hb'
  have hα₀ := le_min_iff.mp (le_min_iff.mp huv).1
  have hα₁ := le_min_iff.mp (le_min_iff.mp huv).2
  obtain ⟨r₀,hr₀,hb0⟩ := hbase α hα hα₀.1 b hb hb'
  obtain ⟨p,l,η,R,hl,hη,hη',hR,hR',h₁⟩ := ha α hα hα₀.2 b hb hb'
  refine ⟨p,l,η,R,hl,hη,hη',hR,hR',?_⟩
  intro J hJ
  obtain ⟨r,hr,h₂⟩ := h₁ J hJ
  refine ⟨min r r₀,lt_min hr hr₀,?_⟩
  intro ρ hρ hρ' hcut
  obtain ⟨m₀,h₃⟩ := h₂ ρ hρ (le_min_iff.mp hρ').1 hcut
  obtain ⟨m₁,h₄⟩ := hb0 ρ hρ (le_min_iff.mp hρ').2
  refine ⟨max m₀ m₁,?_⟩
  intro m hm
  obtain ⟨a,d,hc,hd,hn⟩ := h₃ m ((le_max_left _ _).trans hm)
  refine ⟨a,d,hc,hd,?_⟩
  let W : ℕ := max N ⌈8/ζ⌉₊
  filter_upwards [hn,h₄ m ((le_max_right _ _).trans hm),eventually_ge_atTop W,
    eventually_ge_atTop ⌈(W:ℝ)/b⌉₊] with n hn' heq hw hw'
  intro hnpos π z hz hdev hco _hbaja R' G hRG
  have hle : W ≤ n-parada b n := by
    have hbig := (Nat.le_ceil ((W:ℝ)/b)).trans (Nat.cast_le.mpr hw')
    have hx : (W:ℝ) ≤ b*n := by rw [mul_comm];exact (div_le_iff₀ hb).mp hbig
    have hy : W ≤ ⌈b*(n:ℝ)⌉₊ := Nat.cast_le.mp (hx.trans (Nat.le_ceil _))
    unfold parada
    omega
  have hsize : 8 ≤ ζ*((n-parada b n:ℕ):ℝ) := by
    have hx := (Nat.le_ceil (8/ζ)).trans (Nat.cast_le.mpr ((le_max_right N _).trans hle))
    rw [mul_comm];exact (div_le_iff₀ hζ).mp hx
  obtain ⟨M,u₀,v₀,he⟩ := heq hnpos π z hz hdev hco R' G hRG
  obtain ⟨hpu,F,B,hrest⟩ := hn' hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  obtain ⟨hcl,hf,hg,hrg,hpos⟩ := he
  obtain ⟨⟨hs₁,hs₃⟩,hs₂⟩ := hN (n-parada b n) ((le_max_left _ _).trans hle)
  have hcot := Local.porMascara hα.le hco hRG hcl hf hg hmar hs₂ (hs₁ M hcl hf hg)
  have hy : Symmetric (Precios.original R' G) :=
    Precios.simetria (fun i => (R' i).val) (fun j => (G j).val)
  have hcom := Tercera.suma hcot hy hY hX (hs₃ hcl hf hg hcot) hL ht hpu
  have hch := agrega hcot hy hα.le ht' hL' (hq α hα₁.2) hcom
  obtain ⟨hpre,hlog⟩ := Mezcla.transfiere hcot hy hζ hsize (hp α hα₁.1) hch
  exact ⟨M,u₀,v₀,F,B,hcl,hf,hg,hrg,hpos,hpre,hlog,hrest⟩

end
end ReinasNexos.Empalme

namespace ReinasNexos.Cierre
open ReinasEmpareja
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
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}



variable {γ A : ℝ}


open ReinasRamas

open Balance (motor pares)


/-- Las dos sumas usan solamente diagramas de coste uno. La segunda
se restringe además a la lista de cuatro perfiles marcados. -/
def contactosDos (Y : DatosRama n s J p b B K r D L R C w) :=
  let u := dx (viva L Y.x) 0
  let c := (((2*r)^2:ℝ):ℂ)/2
  Resta.vacio Y = c*Cuadrado.suma (catalogo n D) L R C u Cuadrado.pesoVacio ∧
  Catalogo.marca (motor Y) = c*Cuadrado.suma (catalogo n D) L R C u Cuadrado.pesoMarca


theorem anterior (Y : DatosRama n s J p b B K r D L R C w) (hn : 2 ≤ ordenInsercion J n) :
    contactosDos Y ↔ ReinasEmpareja.Cierre.contactosDos Y := by
  have h := Catalogo.dos (motor Y) (Vacio.sinVuelta Y)
  dsimp only [contactosDos,ReinasEmpareja.Cierre.contactosDos]
  rw [h.1,h.2,Resta.fisica Y (by omega)]

def correspondencia (Y : DatosRama n s J p b B K r D L R C w) :=
  let M := motor Y
  let β := pares Y
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → 0 < a+g → LocalU M (fondoW β) a g) ∧
  (1 ≤ G → 2 ≤ N → contactosDos Y) ∧
  (1 ≤ G → ∀ a < N, 2 ≤ a →
    LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 = blancoMarca (transformada β) (a+1)) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW β) (marcaWick β) a g)


theorem rama (Y : DatosRama n s J p b B K r D L R C w) :
    correspondencia Y ↔ Balance.Local Y := by
  rw [← ReinasEmpareja.Cierre.rama]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,fun hg hn => (anterior Y hn).mp (h₂ hg hn),h₃,h₄⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁,fun hg hn => (anterior Y hn).mpr (h₂ hg hn),h₃,h₄⟩

def B5 : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      correspondencia Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, correspondencia (Z.hija d hd)

theorem reduce : B5 ↔ ReinasRamas.Paso.Cataloga := by
  constructor
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs hU hw Z hZ
    obtain ⟨h₁,h₂⟩ := h (n:=n) (t:=t) hJ hb hb' hK hA hB hs hU hw Z hZ
    exact ⟨(rama _).mp h₁,fun d hd => (rama _).mp (h₂ d hd)⟩
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs hU hw Z hZ
    obtain ⟨h₁,h₂⟩ := h (n:=n) (t:=t) hJ hb hb' hK hA hB hs hU hw Z hZ
    exact ⟨(rama _).mpr h₁,fun d hd => (rama _).mpr (h₂ d hd)⟩


theorem transferencia (filas : B5) (hojas : Empalme.B6) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasRamas.Cierre.transferencia (reduce.mp filas) (Umbral.construye (Empalme.alUmbral hojas))

end
end ReinasNexos.Cierre
