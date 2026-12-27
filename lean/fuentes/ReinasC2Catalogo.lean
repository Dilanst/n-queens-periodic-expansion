import ReinasC2Catalogo.Fondo
import ReinasC2Catalogo.LineaDos
import ReinasC2Catalogo.Ramas
import ReinasC2Catalogo.EnlaceDos

namespace ReinasC2Catalogo.Contacto
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto hiding corte
open ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas ReinasPuente
open ReinasInserta hiding pares
open ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes exterior
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open ReinasTriple.Malla
open ReinasC2Radios.Bandas
open ReinasC2Comparacion (fijo)
open ReinasC2Comparacion.Variacion (fijas contactoExacto mediaContacto precioFijo)
open ReinasC2Campo.Malla (residual)
open ReinasFibras.Malla (conjunto)
open scoped Classical Matrix
noncomputable section

open ReinasC2Conjunto.Malla (cuadrado interiorPar precioInterior)
open ReinasFirmada.Doble (centro sinCorregir)
set_option maxHeartbeats 600000

variable {n : ℕ} {P : Perfil} {N : NucleoL}

def desplaza (a b : ℝ) := (a+b/2)^2

theorem precio {a b v : ℝ} (hb : |b| ≤ v) :
    |a^2+b*a-desplaza a b| ≤ v^2/4 := by
  have he : a^2+b*a-desplaza a b = -(b^2/4) := by unfold desplaza; ring
  rw [he,abs_neg,abs_of_nonneg (by positivity : 0 ≤ b^2/4)]
  have hv : |b|^2 ≤ v^2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at hv
  exact div_le_div_of_nonneg_right hv (by norm_num)

def mitad (P : Perfil) (N : NucleoL) (hn : 0<n) (p : PuntoV n) (z : Linea) :=
  let t := fun i : Fin 4 => lineasHojas hn (caraFisicaV hn p i)
  let B := fun i => N.J z (lineaFis (t i))
  let E := fun i => interiorPar N hn (t i) z
  let w := pesoV P n p
  let u := 3*w^2 - 3/2*w*(areaV P n p + centro P N p)
  u * desplaza (∑ i, B i) (∑ i, E i) +
    (3/2*w^2-u) * ∑ i, desplaza (B i) (E i)

theorem localiza (u w : ℝ) (B E : Fin 4 → ℝ) {r : ℝ} (h : ∀ i, |E i| ≤ r) :
    |(u*((∑ i, B i)^2+(∑ i, E i)*(∑ i, B i)) +
       (3/2*w^2-u)*∑ i, ((B i)^2+E i*B i)) -
      (u * desplaza (∑ i, B i) (∑ i, E i) +
       (3/2*w^2-u)*∑ i, desplaza (B i) (E i))| ≤
      (5*|u|+3/2*|w|^2)*r^2 := by
  have ha := precio (a:=∑ i, B i) (ReinasFirmada.Doble.cuatro h)
  have hb := ReinasFirmada.Doble.cuatro
    (g:=fun i => B i^2+E i*B i-desplaza (B i) (E i)) (fun i => precio (h i))
  rw [add_sub_add_comm,← mul_sub,← mul_sub,← sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hc : |3/2*w^2-u| ≤ 3/2*|w|^2+|u| := by
    exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3/2)])
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul hc hb (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem uniforme (hN : nucleoFisicoJ P N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ (hn : 0<n) (p : PuntoV n) (z : Linea),
      |cuadrado P N hn p z - mitad P N hn p z| ≤ D/(n:ℝ)^2 := by
  obtain ⟨W,hw,hW⟩ := acotada (comparacionPeso hN)
  obtain ⟨A,ha,hA⟩ := cotaCuatroAreas hN.choose
  obtain ⟨Z,hz,hZ⟩ := acotada (cargaConcorde hN)
  obtain ⟨T,ht,hT⟩ := sinCorregir hN
  obtain ⟨C,hc,hC⟩ := precioInterior hN
  let U := 3*W^2+3/2*W*(A+(Z+T))
  have hu : 0 ≤ U := by unfold U; positivity
  refine ⟨(5*U+3/2*W^2)*C^2,by positivity,?_⟩
  filter_upwards [hW,hZ] with n a b hn p z
  let w := pesoV P n p
  let u := 3*w^2-3/2*w*(areaV P n p+centro P N p)
  have hd : |cargaV P N n p - centro P N p| ≤ T := (hT hn p).trans
    (div_le_self ht (by exact_mod_cast (show 1 ≤ n from hn)))
  have hcen : |centro P N p| ≤ Z+T := by
    have h := (abs_sub _ _).trans (add_le_add (b p) hd)
    rw [sub_sub_cancel] at h
    exact h
  have har : |areaV P n p| ≤ A := hA n hn p
  have hv : |w| ≤ W := a p
  have hv2 := pow_le_pow_left₀ (abs_nonneg w) hv 2
  have hu' : |u| ≤ U := by
    unfold u U
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3),abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<3/2)]
    exact add_le_add (mul_le_mul_of_nonneg_left hv2 (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num))
        ((abs_add_le _ _).trans (add_le_add har hcen)) (abs_nonneg _) (by positivity))
  let t := fun i : Fin 4 => lineasHojas hn (caraFisicaV hn p i)
  have he (i : Fin 4) : |interiorPar N hn (t i) z| ≤ C/(n:ℝ) := hC hn z _
  refine (localiza u w (fun i => N.J z (lineaFis (t i))) _ he).trans ?_
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left hu' (by norm_num : (0:ℝ) ≤ 5))
    (mul_le_mul_of_nonneg_left hv2 (by norm_num : (0:ℝ) ≤ 3/2))) (sq_nonneg _)).trans_eq ?_
  rw [div_pow,← mul_div_assoc]

end
end ReinasC2Catalogo.Contacto


namespace ReinasC2Catalogo.Axial
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso.Ensamble (Perfil indice matrizRama polSitios Vivas Admitida izq der
  Coinciden nudosEn pesoDiagrama)
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasMascara (cuatro)
open Raiz
open ReinasC2Respuesta
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3500

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

/-! Respuesta de la red sin sitios explícitos y con todos los enlaces directos.
El término central del producto de dos elecciones se reduce a las vacantes. -/
open Directos

variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)

variable (h : Admitida Y d y l m)

def numeroVacio (d : Diagrama) := (enlaces d).card + 1

def componente (v : ↥(enlaces d)) : ℂ :=
  (Enlace.axial n L R C (izq Y d y l m h v) *
    Enlace.axial n L R C (der Y d y l m h v) / (2 * (s:ℂ)^2)) *
      ∏ j ∈ univ.erase v, factor Y d y l m h j

theorem borra (v : ↥(enlaces d)) :
    Ramas.baseV Y d y l m h (recta d) (univ.erase v) =
      PowerSeries.C ℂ (∏ j ∈ univ.erase v, factor Y d y l m h j) *
        PowerSeries.X ^ ((enlaces d).card - 1) := by
  simp only [Ramas.baseV,Directos.monomio,prod_mul_distrib,prod_const,card_erase_of_mem (mem_univ v),
    card_univ,Fintype.card_coe,map_prod]

theorem arista (k i : ℕ) (v : ↥(enlaces d)) :
    Ramas.interno Y d y l m h (recta d) k i v *
        Ramas.baseV Y d y l m h (recta d) (univ.erase v) =
      PowerSeries.C ℂ (-Compresion.peso Y 0 k i * componente Y d y l m h v) *
        PowerSeries.X ^ (numeroVacio d) := by
  have hp := card_pos.mpr (show (enlaces d).Nonempty from ⟨v.val,v.property⟩)
  have ht : numeroVacio d = 2 + ((enlaces d).card - 1) := by unfold numeroVacio; omega
  rw [borra,ht,pow_add]
  unfold Ramas.interno
  rw [show recta d v = (true,true) from rfl,Enlace.largoAxial]
  simp only [componente,map_mul,map_neg]
  ring

theorem directa (k i : ℕ) (hq : d.q = 0) :
    Ramas.contrae Y d y l m h (recta d) k i =
      PowerSeries.C ℂ (-Compresion.peso Y 0 k i * ∑ v, componente Y d y l m h v) *
        PowerSeries.X ^ (numeroVacio d + marcaD d) := by
  have hx : Red.otros d (recta d) = ∅ := by simp [Red.otros,Directos.recta]
  have hw : Ramas.marca d (recta d) = (PowerSeries.X:Aux) ^ (marcaD d) := by
    simp [Ramas.marca,Red.O,u,marcaD]
  have ht : (Red.otros d (recta d)).card ≤ 1 := by rw [hx,card_empty]; decide
  rw [Ramas.contrae,if_neg (by omega : d.q ≠ 1),if_pos hq,if_pos ht,hw,Ramas.igual,pow_add,← mul_assoc]
  simp only [arista,mul_sum,map_sum,sum_mul]

theorem unaNula (k i : ℕ) (hq : d.q = 1) :
    Ramas.contrae Y d y l m h (recta d) k i = 0 := by
  simp [Ramas.contrae,hq,Red.otros,Directos.recta]

theorem vacantes (k i g : ℕ) (hq : d.q = 0) :
    Red.proyecta Y k i (fun e z =>
      PowerSeries.coeff ℂ (g+libresD d) (Red.reducido Y d y l m h (recta d) e z)) =
    if g+libresD d = numeroVacio d + marcaD d then
      -Cotejo.repetidas Y k i * ∑ v, componente Y d y l m h v
    else 0 := by
  rw [← Sitios.lectura Y k i (g+libresD d) (Red.reducido Y d y l m h (recta d)),
    Ramas.proyecta Y d y l m h (recta d) k i (by omega),directa Y d y l m h k i hq,
    PowerSeries.coeff_C_mul_X_pow,Choques.vacantes]
  rfl

end
end ReinasC2Catalogo.Axial


namespace ReinasC2Catalogo.EntradaRed
open ReinasC2Respuesta
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma
open ReinasC2Radios.Firma (amplitud vertical ejes reparte)
open ReinasC2Comparacion.Respuestas
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasEnlace.General (selloN)
open ReinasFibras.Insercion (disponibles)
open Raiz
open ReinasC2Conjunto.Pares
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 3600

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

def reducida : Prop :=
    (1 < ordenInsercion J n → Ramas.inicial Y (gradoAux (ordenInsercion J n) J)) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → Triangulo.resto Y (ReinasC2Conjunto.Pares.ordinaria Y) Fuente.normal
         (Red.podadoU Y a g) a g = 0) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → Triangulo.resto Y (ReinasC2Conjunto.Pares.marcada Y) Compresion.marcaNormal
         (Red.podadoV Y a g) a g = 0)

theorem equivale : reducida Y ↔ Cotejo.reducida Y := by
  simp only [reducida,Cotejo.reducida,Ramas.identifica]

end
end ReinasC2Catalogo.EntradaRed

namespace ReinasC2Catalogo.Llegada
open ReinasC2Soportes ReinasC2Respuesta
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja ReinasTasas ReinasC2Gamma ReinasC2Conjunto
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 3600

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n}
  {C σ ζ χ δ α B : ℝ}

def mascara (C σ ζ χ δ B : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n) : Prop :=
  ∃ R G : Fin (n-t) → Fin n, numerados π t z R G ∧
    ∃ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v ∧
      ∃ p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ,
        |Fondo.reducido π t z R G u v p| ≤ B/(n:ℝ)^3

def condicion : Prop :=
  ∃ C σ ζ χ δ : ℝ, 1 ≤ C ∧ σ < 1 ∧ 0 < ζ ∧ 0 < χ ∧ 0 < δ ∧
    ∀ K : ℝ, 0 < K → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
      ∀ b : ℝ, 0 < b → b < 1 → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
        0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m 2 n).desvio π (parada b n) z < ρ →
        Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m 2 n).masas π (parada b n) z) (K*α) →
        mascara C σ ζ χ δ B π (parada b n) z

/-- La misma numeración y la misma carta sirven en los dos sentidos.
La constante depende del corte fijo y de la carga, nunca de n ni de la historia. -/
theorem equivale : Coste.condicion ↔ condicion := by
  constructor
  all_goals
    rintro ⟨C,σ,ζ,χ,δ,hC,hσ,hζ,hχ,hδ,h⟩
    refine ⟨C,σ,ζ,χ,δ,hC,hσ,hζ,hχ,hδ,?_⟩
    intro K hK
    obtain ⟨a,ha,h₁⟩ := h K hK
    refine ⟨a,ha,?_⟩
    intro α hα ha' b hb hb'
    obtain ⟨r,hr,h₂⟩ := h₁ α hα ha' b hb hb'
    obtain ⟨r',hr',h₃⟩ := Accion.punto hb hb'
    refine ⟨min r r',lt_min hr hr',?_⟩
    intro ρ hp hp' hs
    obtain ⟨m₀,hm₀⟩ := h₂ ρ hp (le_min_iff.mp hp').1 hs
    obtain ⟨m₁,hm₁⟩ := h₃ ρ hp (le_min_iff.mp hp').2
    refine ⟨max m₀ m₁,?_⟩
    intro m hm
    obtain ⟨B,hB,hm'⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
    have hh := hm₁ m (le_trans (le_max_right _ _) hm)
    let D := 5*α*(C^2 * Real.exp 2)^3 / b^3
    have hD : 0 ≤ D := by unfold D; positivity
    refine ⟨B+D,add_nonneg hB hD,?_⟩
    filter_upwards [hm',hh,Fondo.uniforme hb hb' hC hσ hζ hχ hδ hα.le] with n hn hN hu
    intro hpos π z hlegal hdev hco hba
    have hpt := hN hpos π z hlegal hdev
    obtain ⟨R,G,hRG,M,u,v,he,p,hbound⟩ := hn hpos π z hlegal hdev hco hba
    have hd := hu π z hco hpt R G hRG he p
    refine ⟨R,G,hRG,M,u,v,he,p,?_⟩
    rw [add_div]
    have tr (x y : ℝ) (hx : |x| ≤ B/(n:ℝ)^3) (hy : |x-y| ≤ D/(n:ℝ)^3) :
        |y| ≤ B/(n:ℝ)^3 + D/(n:ℝ)^3 := by
      calc
        |y| = |x + -(x-y)| := by rw [show x + -(x-y) = y by ring]
        _ ≤ |x| + |-(x-y)| := abs_add_le _ _
        _ ≤ _ := by rw [abs_neg]; exact add_le_add hx hy
  · exact tr _ _ hbound hd
  · rw [abs_sub_comm] at hd
    exact tr _ _ hbound hd

theorem transferencia : LlegaTres 2 ↔ condicion :=
  Coste.transferencia.trans equivale

end
end ReinasC2Catalogo.Llegada

namespace ReinasC2Catalogo
open ReinasC2Radios
open ReinasC2Campo.Marca
open ReinasEnlace
open ReinasCoste (sumasFinitas)
open ReinasEmpareja ReinasNexos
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
open ReinasRamas
open Balance (motor pares)
open ReinasFirmada.Cierre ReinasMetas
open ReinasRetorno.Cierre (precio ordinario)
open ReinasFisica ReinasFisica.Cierre
noncomputable section
set_option maxHeartbeats 3600000
set_option Elab.async false
set_option maxRecDepth 1200
open ReinasCierreDos.Borde (bajoU bajoV)

def Inserciones : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      EntradaRed.reducida Z.padre ∧
      ∀ d, ∀ hd : d ∈ opciones n L j, EntradaRed.reducida (Z.hija d hd)

theorem inserciones : Inserciones ↔ ReinasC2Respuesta.Inserciones := by
  constructor
  · intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs hh hP Z hz
    obtain ⟨hy,hc⟩ := h hJ hb hb' hK hA hB hs hh hP Z hz
    exact ⟨(EntradaRed.equivale _).mp hy, fun i hi => (EntradaRed.equivale _).mp (hc i hi)⟩
  intro h n t j J p b B K A r L hJ hb hb' hK hA hB hs hh hP Z hz
  obtain ⟨hy,hc⟩ := h hJ hb hb' hK hA hB hs hh hP Z hz
  exact ⟨(EntradaRed.equivale _).mpr hy, fun i hi => (EntradaRed.equivale _).mpr (hc i hi)⟩


theorem conValor (hi : Inserciones) (hl : Llegada.condicion) (r : ℝ) :
    ConcluyeDos predictorFis ReinasC2Conjunto.primero (Linea.segundo r) ↔
      Tendsto ReinasC2Comparacion.Variacion.defecto atTop (𝓝 r) :=
  (ReinasC2Respuesta.conValor (inserciones.mp hi) (Llegada.equivale.mpr hl)
    (r-Linea.limiteXKK.choose/2)).trans (Linea.identifica r)

theorem existeIff (hi : Inserciones) (hl : Llegada.condicion) :
    ObjetivoFinal ↔ ReinasC2Conjunto.Malla.Refina ReinasC2Comparacion.Variacion.defecto :=
  (ReinasC2Respuesta.existeIff (inserciones.mp hi) (Llegada.equivale.mpr hl)).trans Linea.refina

theorem segundo (hi : Inserciones) (hl : Llegada.condicion)
    (hm : ReinasC2Conjunto.Malla.Refina ReinasC2Comparacion.Variacion.defecto) : ObjetivoFinal :=
  (existeIff hi hl).mpr hm

theorem recinto (hi : Inserciones) (hl : Llegada.condicion)
    (hm : ReinasC2Conjunto.Malla.Refina ReinasC2Comparacion.Variacion.defecto) (a b : ℝ) :
    (∃ y, ConcluyeDos predictorFis ReinasC2Conjunto.primero y ∧ a ≤ y ∧ y ≤ b) ↔
    ReinasC2Conjunto.Banda a b :=
  ReinasC2Respuesta.recinto (inserciones.mp hi) (Llegada.equivale.mpr hl) (Linea.refina.mpr hm) a b

end
end ReinasC2Catalogo
