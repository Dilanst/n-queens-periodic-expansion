import ReinasC2Fisica

/-! Artículo 6. Cancelación de los ejes de la respuesta de primer grado. -/
namespace ReinasC2Restos.Centro
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasC2Respuesta ReinasC2Catalogo ReinasC2Filas
open ReinasC2Cierre.Inserciones (ordinarios primera ramaHija)
open ReinasTrayecto (memAtomo atomos)
open Raiz ReinasC2Fisica.Hijas
open ReinasFibras.Insercion ReinasFibras.Tubo
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3600

variable {n s j J p : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)


/-- Los dos ejes son los del catálogo restringidos a las líneas vivas. -/
def Ejes (n : ℕ) (D L R C : Finset ℕ) : Prop :=
  (∀ i, i ∈ R ↔ i ∈ ejesF n D ∧ i ∈ L) ∧
  (∀ j, j ∈ C ↔ j ∈ ejesC n D ∧ j ∈ L)

def sitios (n : ℕ) (D L : Finset ℕ) := (activos n D L).filter fun e => e.card = 4

include Y in
theorem par {i j : ℕ} (hi : i ∈ R) (hj : j ∈ C) :
    ({i,j} : At) ∈ activos n D L ∧ i ≠ j := by
  refine ⟨mem_filter.mpr ⟨Y.H.pares i hi j hj,?_⟩,fun hij =>
    disjoint_left.mp Y.H.separa (hij ▸ hi) hj⟩
  intro k hk
  rcases mem_insert.mp hk with h|h
  · exact h.symm ▸ Y.H.filas hi
  exact (mem_singleton.mp h).symm ▸ Y.H.cols hj

include Y in
theorem parte (hh : Ejes n D L R C) (f : At → ℂ)
    (hv : ∀ i ∈ L, i ∉ R → i ∉ C → f {i} = 0) :
    (∑ e ∈ activos n D L, f e) =
    (∑ e ∈ sitios n D L, f e) + ∑ i ∈ R, ∑ j ∈ C, f {i,j} := by
  let p : ℕ × ℕ → At := fun z => {z.1,z.2}
  have h1 : ∀ z ∈ R ×ˢ C, p z ∈ activos n D L ∧ (p z).card ≠ 4 := by
    rintro ⟨i,j⟩ hz
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    obtain ⟨he,hn⟩ := par Y hi hj
    exact ⟨he,by simp [p,hn]⟩
  have hinj : Set.InjOn p ↑(R ×ˢ C) := by
    rintro ⟨i,j⟩ hz ⟨k,l⟩ hw he
    change ({i,j} : At) = {k,l} at he
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    obtain ⟨hk,hl⟩ := mem_product.mp hw
    have hi' : i ∈ ({k,l} : At) := he ▸ mem_insert_self _ _
    have hj' : j ∈ ({k,l} : At) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    have hil := (par Y hi hl).2
    have hjk := (par Y hk hj).2.symm
    simp only [mem_insert,mem_singleton,hil,hjk,or_false,false_or] at hi' hj'
    exact Prod.ext hi' hj'
  rw [← sum_filter_add_sum_filter_not (activos n D L) (fun e => e.card = 4) f]
  refine congrArg (fun a => (∑ e ∈ sitios n D L, f e) + a) ?_
  change (∑ e ∈ (activos n D L).filter (fun e => ¬e.card = 4), f e) = ∑ i ∈ R, ∑ j ∈ C, f {i,j}
  rw [← sum_product' (f:=fun i j => f {i,j})]
  change _ = ∑ z ∈ R ×ˢ C, f (p z)
  rw [← sum_image hinj]
  symm
  refine sum_subset ?_ ?_
  · intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr (h1 z hz)
  intro e he hne
  obtain ⟨hea,h4⟩ := mem_filter.mp he
  have hs : e ⊆ L := (mem_filter.mp hea).2
  rcases enCatalogo.mp (mem_filter.mp hea).1 with he'|⟨i,hi,j,hj,rfl⟩
  · rcases (memAtomo.mp he').2 with ⟨i,j,rfl⟩|⟨k,hk,_,rfl⟩
    · exact (h4 (ReinasMascara.cardCuatro i j)).elim
    refine hv k (hs (mem_singleton_self k)) ?_ ?_
    · intro h
      have := (enFilas.mp ((hh.1 k).mp h).1).2
      omega
    intro h
    have := (enColumnas.mp ((hh.2 k).mp h).1).2.2
    omega
  exact (hne (mem_image.mpr ⟨(i,j),mem_product.mpr
    ⟨(hh.1 i).mpr ⟨hi,hs (mem_insert_self _ _)⟩,
     (hh.2 j).mpr ⟨hj,hs (mem_insert_of_mem (mem_singleton_self _))⟩⟩,rfl⟩)).elim

/-- Centrado de los dos ejes por suma de los pivotes. -/
def medio (L R C : Finset ℕ) (g : At → ℂ) (e : At) :=
  ∑ x ∈ R, ∑ y ∈ C, centra L R C x y g e

theorem conserva (k : ℕ) (g : At → ℂ) :
    (∑ e ∈ activos n D L, amplitud Y k e * medio L R C g e) =
      (s:ℂ)^2 * ∑ e ∈ activos n D L, amplitud Y k e * g e := by
  conv_lhs => simp only [medio,mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ x, (∑ e ∈ activos n D L, ∑ y ∈ C, amplitud Y k e *
      centra L R C x y g e) = ∑ y ∈ C, ∑ e ∈ activos n D L, amplitud Y k e *
      centra L R C x y g e from fun x => sum_comm]
  simp only [centra,quitaLineas Y k g,sum_const,nsmul_eq_mul,Y.H.nr,Y.H.nc]
  ring

include Y in
theorem filasCero {i : ℕ} (hi : i ∈ R) (g : At → ℂ) :
    ∑ j ∈ C, medio L R C g {i,j} = 0 := by
  unfold medio
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  calc
    _ = ∑ j ∈ C, ∑ y ∈ C, (g {i,j} - (g {i,y} + (g {x,j} - g {x,y}))) := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun y hy => ?_
      exact parCentrado Y hi hj x y g
    _ = 0 := by
      simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      ring

include Y in
theorem columnasCero {j : ℕ} (hj : j ∈ C) (g : At → ℂ) :
    ∑ i ∈ R, medio L R C g {i,j} = 0 := by
  unfold medio
  calc
    _ = ∑ i ∈ R, ∑ x ∈ R, ∑ y ∈ C,
          (g {i,j} - (g {i,y} + (g {x,j} - g {x,y}))) := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      exact parCentrado Y hi hj x y g
    _ = 0 := by
      simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      ring

variable {m : ℕ} (X : DatosRama n s J p b B K r D L R C (ReinasRefina.via n m D))

theorem valor (hh : Ejes n D L R C) {i j : ℕ} (hi : i ∈ R) (hj : j ∈ C) :
    X.x {i,j} = fun z => ((1-z)*(m:ℂ)⁻¹)*Complex.exp (X.v i z + X.v j z) := by
  obtain ⟨hp,hne⟩ := par X hi hj
  have ha : ({i,j} : At) ∉ atomos n D := by
    intro h
    have hc : ({i,j} : At).card = 2 := by simp [hne]
    rcases (memAtomo.mp h).2 with ⟨u,v,h⟩|⟨l,_,_,h⟩
    · rw [h,ReinasMascara.cardCuatro] at hc
      omega
    rw [h,card_singleton] at hc
    omega
  have ho : parOrigen (ejesF n D) (ejesC n D) {i,j} :=
    ⟨i,((hh.1 i).mp hi).1,j,((hh.2 j).mp hj).1,rfl⟩
  have hx : X.x {i,j} = fun z => ((1-z)*(m:ℂ)⁻¹)*Complex.exp (X.v i z + X.v j z) := by
    funext z
    rw [X.hcal _ hp]
    change parOrigen (filas n D) (ReinasCorrespondencia.columnas n D) {i,j} at ho
    simp [ReinasRefina.via,recorrido,precioOrigen,ha,ho,hne]
  exact hx

/-- La rama puede haberse reequilibrado. El factor exponencial en el
origen se elimina por su valor físico, sin escoger un logaritmo. -/
theorem derivada (hh : Ejes n D L R C) {i j : ℕ} (hi : i ∈ R) (hj : j ∈ C) :
    amplitud X 0 {i,j} =
      ((2*r:ℝ):ℂ) * (-(s:ℂ)⁻¹ + (s:ℂ)⁻¹ * (deriv (X.v i) 0 + deriv (X.v j) 0)) := by
  obtain ⟨hp,_⟩ := par X hi hj
  have hx := valor X hh hi hj
  have hor : (m:ℂ)⁻¹ * Complex.exp (X.v i 0 + X.v j 0) = (s:ℂ)⁻¹ := by
    have h := X.ho _ hp
    have hp' : parOrigen R C {i,j} := ⟨i,hi,j,hj,rfl⟩
    simpa [hx,precioOrigen,hp'] using h
  have hd := ((((hasDerivAt_id' (0:ℂ)).const_sub 1).mul_const (m:ℂ)⁻¹).mul
    (((X.hv i (X.H.filas hi)).differentiableAt.hasDerivAt.add
      (X.hv j (X.H.cols hj)).differentiableAt.hasDerivAt).cexp))
  rw [amplitud,activa hp,escalon,jetSig,jetCero,dslope_same,hx,hd.deriv]
  simp only [← hor]
  ring

/-- Las componentes aditivas se anulan antes de acotar. -/
theorem anulaEjes (hh : Ejes n D L R C) (g : At → ℂ) :
    (∑ i ∈ R, ∑ j ∈ C, amplitud X 0 {i,j} * medio L R C g {i,j}) = 0 := by
  let u := fun i => ((2*r:ℝ):ℂ) * (-(s:ℂ)⁻¹ + (s:ℂ)⁻¹ * deriv (X.v i) 0)
  let v := fun j => ((2*r:ℝ):ℂ) * ((s:ℂ)⁻¹ * deriv (X.v j) 0)
  calc
    _ = ∑ i ∈ R, ∑ j ∈ C, (u i * medio L R C g {i,j} + v j * medio L R C g {i,j}) := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      rw [derivada X hh hi hj]
      dsimp only [u,v]
      ring
    _ = 0 := by
      simp only [sum_add_distrib]
      refine (congrArg₂ (fun a b : ℂ => a+b) ?_ ?_).trans (show (0:ℂ)+0 = 0 from add_zero 0)
      · refine sum_eq_zero fun i hi => ?_
        rw [← mul_sum,filasCero X hi,mul_zero]
      rw [sum_comm]
      refine sum_eq_zero fun j hj => ?_
      rw [← mul_sum,columnasCero X hj,mul_zero]

def reduce (L R C : Finset ℕ) (s : ℕ) (g : At → ℂ) (e : At) :=
  medio L R C g e / (s:ℂ)^2

theorem cuatroSolo (hh : Ejes n D L R C) (g : At → ℂ) :
    (∑ e ∈ activos n D L, amplitud X 0 e * g e) =
    ∑ e ∈ sitios n D L, amplitud X 0 e * reduce L R C s g e := by
  have hv : ∀ i ∈ L, i ∉ R → i ∉ C → amplitud X 0 {i} * medio L R C g {i} = 0 := by
    intro i hi hR hC
    have hz : medio L R C g {i} = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
        anula X hx hy g (Or.inl ⟨i,hi,hR,hC,rfl⟩)
    rw [hz,mul_zero]
  have he := conserva X 0 g
  rw [parte X hh _ hv,anulaEjes X hh,add_zero] at he
  have hs : (s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr X.hs.ne'
  simp only [reduce,← mul_div_assoc,← sum_div,he,mul_div_cancel_left₀ _ (pow_ne_zero 2 hs)]

def cruz (X : DatosRama n s J p b B K r D L R C (ReinasRefina.via n m D))
    (H : At → At → ℂ) : ℂ :=
  ∑ z ∈ sitios n D L, amplitud X 0 z *
    ∑ e ∈ sitios n D L, amplitud X 0 e *
      reduce L R C s (fun a => reduce L R C s (H a) z) e

theorem dosExtremos (hh : Ejes n D L R C) (H : At → At → ℂ) :
    Red.proyecta X 0 0 H = cruz X H := by
  unfold Red.proyecta
  simp only [← mul_sum]
  simp_rw [fun e => cuatroSolo X hh (H e)]
  simp only [mul_sum]
  rw [sum_comm]
  unfold cruz
  refine sum_congr rfl fun z _ => ?_
  rw [← cuatroSolo X hh (fun a => reduce L R C s (H a) z),mul_sum]
  exact sum_congr rfl fun e _ => mul_left_comm _ _ _

theorem padreEjes (n : ℕ) (L : Finset ℕ) : Ejes n L L (ejesF n L) (ejesC n L) := by
  constructor
  · intro i
    exact ⟨fun h => ⟨h,(enFilas.mp h).1⟩,And.left⟩
  intro j
  exact ⟨fun h => ⟨h,(enColumnas.mp h).1⟩,And.left⟩

theorem hijaEjes (n : ℕ) (D L : Finset ℕ) :
    Ejes n D L (ejesF n D ∩ L) (ejesC n D ∩ L) :=
  ⟨fun _ => mem_inter,fun _ => mem_inter⟩

open ReinasFirmada (TieneTubo)
open ReinasC2Cierre.Inserciones (contraste amplitudPadre)

theorem padreContraste (Z : MotoresFila n s j J p b B K r L) (h : TieneTubo Z A)
    (G : At → At → Dos) (H : Red.Doble) (a g : ℕ) :
    contraste n s L G H a g = 0 ↔
    cruz Z.padre (fun e z => lee (G e z) (a-1) g - H e z (a-1) g) = 0 := by
  rw [← dosExtremos Z.padre (padreEjes n L)]
  have hr : ((2*r:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) Z.padre.e.positiva).ne'
  have he : Red.proyecta Z.padre 0 0 (fun e z => lee (G e z) (a-1) g - H e z (a-1) g) =
      ((2*r:ℝ):ℂ)^2 * contraste n s L G H a g := by
    simp only [Red.proyecta,contraste,mul_sum]
    refine sum_congr rfl fun e he => sum_congr rfl fun z hz => ?_
    rw [amplitudPadre Z h 0 e he,amplitudPadre Z h 0 z hz,if_pos rfl,if_pos rfl]
    ring
  rw [he,mul_eq_zero,or_iff_right (pow_ne_zero 2 hr)]

theorem parInicial (hh : Ejes n D L R C) (hN : 1 < ordenInsercion J n) (g : ℕ) :
    Pares.red X (redU X 1 g) 0 1 g = cruz X (Red.nucleoU X g) ∧
    Pares.red X (redV X 1 g) 0 1 g = cruz X (Red.nucleoV X g) := by
  exact ⟨(Red.paresU X hN g).trans (dosExtremos X hh _),
    (Red.paresV X hN g).trans (dosExtremos X hh _)⟩

/-- Producto de las dos variaciones de orden estrictamente positivo.
No incluye ninguno de los dos extremos de la convolución. -/
def interiorPar (f g : ℂ → ℂ) (k : ℕ) :=
  ∑ l ∈ range k, jet f (l+1) * jet g (k-l)

theorem abreProducto {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (k : ℕ) :
    jet (fun t => f t*g t) (k+1) =
      f 0 * jet g (k+1) + jet f (k+1)*g 0 + interiorPar f g k := by
  rw [jetProducto hf hg,sum_range_succ,sum_range_succ' (n:=k)]
  simp only [Nat.sub_self,Nat.sub_zero,jetCero,Nat.succ_sub_succ_eq_sub,interiorPar]
  ring

theorem analitica (hh : Ejes n D L R C) {i j : ℕ} (hi : i ∈ R) (hj : j ∈ C) :
    AnalyticAt ℂ (X.x {i,j}) 0 := by
  rw [valor X hh hi hj]
  exact ((analyticAt_const.sub analyticAt_id).mul analyticAt_const).mul
    (((X.hv i (X.H.filas hi)).add (X.hv j (X.H.cols hj))).cexp)

theorem inicio {i j : ℕ} (hi : i ∈ R) (hj : j ∈ C) :
    X.x {i,j} 0 = (s:ℂ)⁻¹ := by
  have hp : parOrigen R C {i,j} := ⟨i,hi,j,hj,rfl⟩
  simpa [precioOrigen,hp] using X.ho _ (par X hi hj).1

/-- El menor axial se anula como identidad de funciones. -/
theorem menor (hh : Ejes n D L R C) {i j x y : ℕ}
    (hi : i ∈ R) (hj : j ∈ C) (hx : x ∈ R) (hy : y ∈ C) :
    (fun t => X.x {i,j} t * X.x {x,y} t) = (fun t => X.x {i,y} t * X.x {x,j} t) := by
  funext t
  rw [valor X hh hi hj,valor X hh hx hy,valor X hh hi hy,valor X hh hx hj]
  simp only [Complex.exp_add]
  ring

def producto (k i j x y : ℕ) : ℂ :=
  ((k:ℂ)+1) * ((2*r:ℝ):ℂ)^(k+1) * (s:ℂ) *
    (interiorPar (X.x {i,y}) (X.x {x,j}) k - interiorPar (X.x {i,j}) (X.x {x,y}) k)

theorem jetMixto (hh : Ejes n D L R C) (k : ℕ) {i j x y : ℕ}
    (hi : i ∈ R) (hj : j ∈ C) (hx : x ∈ R) (hy : y ∈ C) :
    amplitud X k {i,j} - amplitud X k {i,y} - amplitud X k {x,j} + amplitud X k {x,y} =
      producto X k i j x y := by
  have h := congrArg (fun f => jet f (k+1)) (menor X hh hi hj hx hy)
  dsimp only at h
  rw [abreProducto (analitica X hh hi hj) (analitica X hh hx hy),
      abreProducto (analitica X hh hi hy) (analitica X hh hx hj),
      inicio X hi hj,inicio X hx hy,inicio X hi hy,inicio X hx hj] at h
  have hs : (s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr X.hs.ne'
  have ht := congrArg (fun z => (s:ℂ)*z) h
  simp only [mul_add, mul_inv_cancel_left₀ hs,show ∀ a : ℂ, (s:ℂ) * (a * (s:ℂ)⁻¹) = a by intro a; rw [mul_comm a, mul_inv_cancel_left₀ hs]] at ht
  simp only [amplitud,activa (par X hi hj).1,activa (par X hi hy).1,activa (par X hx hj).1,
    activa (par X hx hy).1,escalon,producto]
  linear_combination ((k:ℂ)+1) * ((2*r:ℝ):ℂ)^(k+1) * ht

/-- Cualquier inserción de la rama con dos ejes. La parte no aditiva
consume dos variaciones de órdenes positivos. -/
theorem retira (hh : Ejes n D L R C) (k : ℕ) (g : At → ℂ)
    {x y : ℕ} (hx : x ∈ R) (hy : y ∈ C) :
    (s:ℂ)^2 * (∑ e ∈ activos n D L, amplitud X k e * g e) =
      (∑ e ∈ sitios n D L, amplitud X k e * medio L R C g e) +
      ∑ i ∈ R, ∑ j ∈ C, producto X k i j x y * medio L R C g {i,j} := by
  have hv : ∀ i ∈ L, i ∉ R → i ∉ C → amplitud X k {i} * medio L R C g {i} = 0 := by
    intro i hi hR hC
    have hz : medio L R C g {i} = 0 :=
      sum_eq_zero fun t ht => sum_eq_zero fun u hu =>
        anula X ht hu g (Or.inl ⟨i,hi,hR,hC,rfl⟩)
    rw [hz,mul_zero]
  rw [← conserva X k,parte X hh _ hv]
  apply congrArg (_ + ·)
  let w := fun i j => amplitud X k {i,j}
  let b := fun i j => medio L R C g {i,j}
  have h₁ : (∑ i ∈ R, ∑ j ∈ C, w i y*b i j) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_sum,show ∑ j ∈ C, b i j = 0 from filasCero X hi g,mul_zero]
  have h₂ : (∑ i ∈ R, ∑ j ∈ C, w x j*b i j) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [← mul_sum,show ∑ i ∈ R, b i j = 0 from columnasCero X hj g,mul_zero]
  have h₃ : (∑ i ∈ R, ∑ j ∈ C, w x y*b i j) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [← mul_sum,show ∑ j ∈ C, b i j = 0 from filasCero X hi g,mul_zero]
  symm
  calc
    _ = ∑ i ∈ R, ∑ j ∈ C, (w i j - w i y - w x j + w x y)*b i j := by
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      exact congrArg (· * b i j) (jetMixto X hh k hi hj hx hy).symm
    _ = _ := by simp only [add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,h₁,h₂,h₃,
      add_zero,sub_zero]; rfl

end
end ReinasC2Restos.Centro
