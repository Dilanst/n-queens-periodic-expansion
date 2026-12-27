import ReinasC2Respuesta.RedDos

/-! Recorte por sitios y perfiles simultáneo en cada orden. -/
namespace ReinasC2Respuesta.Red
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
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3500

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

section Factores

abbrev Z := (PowerSeries.X : Dos)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (F : ι → Dos)

omit [Fintype ι] [DecidableEq ι] in
theorem factores (h : ∀ i ∈ S, O (F i) = 0) (E T : Finset ι)
    (he : E ⊆ S) (ht : E ⊆ T) (k : ℕ) (hk : k ≤ E.card) :
    Z^k ∣ ∏ i ∈ T, F i := by
  refine (pow_dvd_pow Z hk).trans (dvd_trans ?_ (prod_dvd_prod_of_subset E T F ht))
  rw [← prod_const]
  exact prod_dvd_prod_of_dvd _ _ fun i hi => PowerSeries.X_dvd_iff.mpr (h i (he hi))

omit [DecidableEq ι] in
theorem intacto (h : ∀ i ∈ S, O (F i) = 0) :
    Z^S.card ∣ ∏ i, F i :=
  factores S F h S univ (Subset.refl _) (subset_univ _) _ le_rfl

theorem quita (h : ∀ i ∈ S, O (F i) = 0) (v : ι) (a : ℕ) (ha : 1 ≤ a) :
    Z^(S.card-a) ∣ ∏ i ∈ univ.erase v, F i :=
  factores S F h (S.erase v) _ (erase_subset v S) (erase_subset_erase v (subset_univ _)) _
    (by
      have hv : S.card-1 ≤ (S.erase v).card := pred_card_le_card_erase
      omega)

theorem quitaDos (h : ∀ i ∈ S, O (F i) = 0) (v w : ι) :
    Z^(S.card-2) ∣ ∏ i ∈ (univ.erase v).erase w, F i := by
  apply factores S F h ((S.erase v).erase w) _
    ((erase_subset _ _).trans (erase_subset _ _))
    (erase_subset_erase _ (erase_subset_erase _ (subset_univ _)))
  have hv : S.card-1 ≤ (S.erase v).card := pred_card_le_card_erase
  have hw : (S.erase v).card-1 ≤ ((S.erase v).erase w).card := pred_card_le_card_erase
  omega

theorem primera (h : ∀ i ∈ S, O (F i) = 0) (G : ι → Dos) :
    Z^(S.card-1) ∣ ∑ v, G v * ∏ i ∈ univ.erase v, F i := by
  exact Finset.dvd_sum fun v _ => dvd_mul_of_dvd_right (quita S F h v 1 le_rfl) _

theorem dosDistintos (h : ∀ i ∈ S, O (F i) = 0) (G : ι → Dos) (v : ι) :
    Z^(S.card-2) ∣ ∑ w ∈ univ.erase v, G w * ∏ i ∈ (univ.erase v).erase w, F i := by
  exact Finset.dvd_sum fun w _ => dvd_mul_of_dvd_right (quitaDos S F h v w) _

theorem junto {A B : Dos} {p r i j : ℕ}
    (hi : Z^(p-i) ∣ A) (hj : Z^(r-j) ∣ B) (h : i+j = 2) (u : Dos) :
    Z^(p+r-2) ∣ A * u * B := by
  have hm := mul_dvd_mul (dvd_mul_of_dvd_left hi u) hj
  rw [← pow_add] at hm
  exact (pow_dvd_pow Z (by omega : p+r-2 ≤ p-i + (r-j))).trans hm

end Factores

section Forma
variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)

def masas (v : Fin d.q) := masaAt Y (cuatro (y v).1 (y v).2)

theorem sinSitio (v : Fin d.q) (_ : v ∈ univ) : O (masas Y d y v) = 0 :=
  masaCero Y _

theorem productoSitios (hy : Vivas d y D L) :
    Z^d.q ∣ polSitios (Balance.motor Y).etiquetas d y := by
  have h : polSitios (Balance.motor Y).etiquetas d y = ∏ v, masas Y d y v := by
    rw [Ensamble.sitioFisico]
    exact prod_congr rfl fun i _ => by
      simp only [ReinasMetas.Exterior.sitio,if_pos (hy i),masas,masaAt]
  rw [h]
  simpa only [card_univ,Fintype.card_fin] using intacto _ _ (sinSitio Y d y)

theorem restaUno (e : At) : Z^(d.q-1) ∣ externa Y d y e := by
  simpa only [card_univ,Fintype.card_fin,externa,indica,masas] using
    primera _ _ (sinSitio Y d y) (indica d y e)

theorem restaDos (e z : At) : Z^(d.q-2) ∣ dosExternas Y d y e z := by
  unfold dosExternas
  apply Finset.dvd_sum
  intro v _
  apply dvd_mul_of_dvd_right
  simpa only [card_univ,Fintype.card_fin,masas] using
    dosDistintos _ _ (sinSitio Y d y) (indica d y z) v

variable (h : Admitida Y d y l m) (t : ↥(enlaces d) → Perfil)

theorem sinDirecto (v : ↥(enlaces d)) (hv : v ∈ otros d t) :
    O (via Y d y l m h t v) = 0 := by
  rw [Raiz.via,lecturaDirecta,directo,if_neg (mem_filter.mp hv).2]

theorem restaEnlace (e : At) :
    Z^((otros d t).card-1) ∣ vestidos Y d y l m h t e :=
  primera _ _ (sinDirecto Y d y l m h t) (cambio Y d y l m h t e)

theorem restaEnlaces (e z : At) :
    Z^((otros d t).card-2) ∣ dosVestidos Y d y l m h t e z := by
  unfold dosVestidos
  dsimp only
  apply Finset.dvd_sum
  intro v _
  apply dvd_add
  · exact dvd_mul_of_dvd_right (quita _ _ (sinDirecto Y d y l m h t) v 2 (by decide)) _
  exact dvd_mul_of_dvd_right
    (dosDistintos _ _ (sinDirecto Y d y l m h t) (cambio Y d y l m h t z) v) _

theorem minimo (hy : Vivas d y D L) (e z : At) :
    Z^(d.q+(otros d t).card-2) ∣ pareja Y d y l m h t e z := by
  have hw := intacto _ _ (sinDirecto Y d y l m h t)
  unfold pareja
  apply dvd_add
  · apply dvd_add
    · exact junto (j:=0) (restaDos Y d y e z) hw rfl _
    exact junto (restaUno Y d y e) (restaEnlace Y d y l m h t z) rfl _
  apply dvd_add
  · exact junto (restaUno Y d y z) (restaEnlace Y d y l m h t e) rfl _
  exact junto (i:=0) (productoSitios Y d y hy) (restaEnlaces Y d y l m h t e z) rfl _

theorem sobra (hy : Vivas d y D L) (e z : At) (j g : ℕ)
    (hk : j+2 < d.q + (otros d t).card) :
    lee (pareja Y d y l m h t e z) j g = 0 := by
  rw [lee,PowerSeries.X_pow_dvd_iff.mp (minimo Y d y l m h t hy e z) j (by omega),map_zero]

end Forma

section Recorte
variable (d : Diagrama) (y : Fin d.q → Fin n × Fin n) (l : Fin d.m → ℤ) (m : ℤ)

def codigo : Doble := fun e z j g =>
  if h : Admitida Y d y l m then
    ∑ t : ↥(enlaces d) → Perfil with d.q + (otros d t).card ≤ j+2,
      lee (pareja Y d y l m h t e z) j (g+(libres (molde (D:=d) 0 t)).card)
  else 0

theorem lecturaCodigo (hy : Vivas d y D L) :
    asignacion Y d y l m = codigo Y d y l m := by
  funext e z j g
  unfold asignacion codigo
  split
  next h =>
    simp only [sum_apply,Raiz.lectura]
    symm
    exact sum_filter_of_ne fun t _ ht => le_of_not_gt fun hk =>
      ht (sobra Y d y l m h t hy e z j _ hk)
  rfl

def poda : Doble :=
  let T := (Balance.motor Y).T
  pesoDiagrama Y d • ∑ z : Fin d.q → Fin n × Fin n with Vivas d z D L,
    ∑ i ∈ nudosEn T d, ∑ j ∈ d.lineasMarca T with Coinciden T d z i j,
      codigo Y d z i j

theorem lecturaPoda : estructura Y d = poda Y d := by
  unfold estructura poda
  apply congrArg (fun v : Doble => pesoDiagrama Y d • v)
  exact sum_congr rfl fun y hy => sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    lecturaCodigo Y d y i j (mem_filter.mp hy).2

end Recorte

def podadoU (a g : ℕ) : Doble :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g • ((∑ j ∈ range (a+1+3*g+1),
    ∑ d ∈ (sumasFinitas j T).1.choose, poda Y d) +
    (fun e => Raiz.lectura (coronaDoble Y e) 0))

def podadoV (a g : ℕ) : Doble :=
  let T := (Balance.motor Y).T
  (s:ℂ)^g • ∑ j ∈ range (a+1+3*g),
    ∑ d ∈ (sumasFinitas (j+1) T).2.choose, poda Y d

theorem identidadU (a g : ℕ) : abanico Y a g = podadoU Y a g := by
  simp only [abanico,podadoU,lecturaPoda]

theorem identidadV (a g : ℕ) : testigo Y a g = podadoV Y a g := by
  simp only [testigo,podadoV,lecturaPoda]

theorem ladoPodadoU (a g : ℕ) (ha : a < ordenInsercion J n) :
    Pares.lado Y (Pares.ordinaria Y) (redU Y a g) a g =
    diferencia Y (Pares.ordinaria Y) (podadoU Y a g) a g := by
  rw [ladoU Y a g ha,identidadU]

theorem ladoPodadoV (a g : ℕ) (ha : a < ordenInsercion J n) :
    Pares.lado Y (Pares.marcada Y) (redV Y a g) a g =
    diferencia Y (Pares.marcada Y) (podadoV Y a g) a g := by
  rw [ladoV Y a g ha,identidadV]

section Traza

def relacion (n : ℕ) (e : At) (i j : Linea) : ℂ :=
  if i ≠ j ∧ i ∈ soporte n e ∧ j ∈ soporte n e then 1 else 0

def termino (n : ℕ) (L : Finset ℕ) (e : At) (i j : ↥(soporte n L)) : ℂ :=
  ∑ v : ↥(soporte n L), -(if i.val = v.val then (1:ℂ) else 0) * relacion n e v j

/-- Entrada del producto del campo de torres por el contacto de un átomo. -/
def pendiente (n s : ℕ) (L R C : Finset ℕ) (e : At) (i j : ↥(soporte n L)) : ℂ :=
  ∑ v : ↥(soporte n L), (dTorres (soporte n R) (soporte n C) s i v : ℂ) * relacion n e v j

theorem entradaAfin (n s : ℕ) (R C : Finset ℕ) (e : At) (i v j : Linea) :
    O (-((Ensamble.identidadT i v - Ensamble.campoT (soporte n R) (soporte n C) s i v) *
      contacto n e v j)) =
      PowerSeries.C ℂ (-(if i = v then (1:ℂ) else 0) * relacion n e v j) +
      PowerSeries.C ℂ ((dTorres (soporte n R) (soporte n C) s i v : ℂ) * relacion n e v j) *
        PowerSeries.X := by
  unfold Ensamble.identidadT Ensamble.campoT contacto relacion
  split_ifs <;> simp [O,fija,u]
  ring

theorem pasoAfin (e : At) (i j : ↥(soporte n L)) :
    O (Raiz.paso n s L R C e i j) =
      PowerSeries.C ℂ (termino n L e i j) +
      PowerSeries.C ℂ (pendiente n s L R C e i j) * PowerSeries.X := by
  simp only [Raiz.paso,fondoMat,direccion,Matrix.neg_apply,Matrix.mul_apply,
    matriz,Ensamble.baseT,← sum_neg_distrib,map_sum,entradaAfin,
    sum_add_distrib,termino,pendiente,sum_mul]

theorem cuadratico {g : ℕ} (hg : 2 ≤ g) (a b c d : ℂ) :
    PowerSeries.coeff ℂ g ((PowerSeries.C ℂ a + PowerSeries.C ℂ b * PowerSeries.X) *
      (PowerSeries.C ℂ c + PowerSeries.C ℂ d * PowerSeries.X)) =
      if g = 2 then b*d else 0 := by
  have hm :
      (PowerSeries.C ℂ a + PowerSeries.C ℂ b * PowerSeries.X) *
      (PowerSeries.C ℂ c + PowerSeries.C ℂ d * PowerSeries.X) =
      PowerSeries.C ℂ (a*c) + PowerSeries.C ℂ (a*d+b*c)*PowerSeries.X^1 +
      PowerSeries.C ℂ (b*d)*PowerSeries.X^2 := by
    simp only [map_mul,map_add]
    ring
  rw [hm,map_add,map_add,PowerSeries.coeff_C_mul_X_pow,PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_C,if_neg (by omega : g ≠ 0),if_neg (by omega : g ≠ 1),zero_add,zero_add]

def huella (n s : ℕ) (L R C : Finset ℕ) (e z : At) : ℂ :=
  ∑ i, ∑ j, pendiente n s L R C e i j * pendiente n s L R C z j i

theorem trazaProducto (e z : At) {g : ℕ} (hg : 2 ≤ g) :
    PowerSeries.coeff ℂ g (O (Matrix.trace (Raiz.paso n s L R C e * Raiz.paso n s L R C z))) =
      if g = 2 then huella n s L R C e z else 0 := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,map_sum,map_mul,pasoAfin,cuadratico hg]
  by_cases h : g = 2
  · simp only [if_pos h,huella]
  simp only [if_neg h,sum_const_zero]

theorem aroExplicito (e z : At) {g : ℕ} (hg : 2 ≤ g) :
    PowerSeries.coeff ℂ g (aro n s L R C e z) =
      if g = 2 then (1/2:ℂ) * huella n s L R C e z else 0 := by
  unfold aro
  dsimp only
  rw [Matrix.trace_add,Matrix.trace_mul_comm (Raiz.paso n s L R C z) (Raiz.paso n s L R C e),
    map_mul,map_add,show O (fija (1/4)) = PowerSeries.C ℂ (1/4) from rfl,
    PowerSeries.coeff_C_mul,map_add,trazaProducto e z hg]
  split <;> ring

end Traza

end
end ReinasC2Respuesta.Red
