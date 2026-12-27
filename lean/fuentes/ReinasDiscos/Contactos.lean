import ReinasComponentes

namespace ReinasDiscos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open scoped Classical
noncomputable section
set_option maxHeartbeats 4400000
variable {n : ℕ}

/-- Las cuatro igualdades se imponen sobre los índices enteros.
Dos casillas idénticas contribuyen cuatro veces. -/
theorem cuentaContactos (hn : 0 < n) (p q : PuntoV n) :
    comunesV p q =
      (if q.1 = p.1 then 1 else 0) + (if q.2 = p.2 then 1 else 0) +
      (if idD q.1 q.2 = idD p.1 p.2 then 1 else 0) +
      (if idA q.1 q.2 = idA p.1 p.2 then 1 else 0) := by
  have hu : (∑ i ∈ inc n (raiz n) (atomoCeldaV p),
      if i ∈ soportePuntoV q then (1:ℝ) else 0) = comunesV p q := by
    simp [comunesV,soportePuntoV,← sum_filter,filter_mem_eq_inter]
  rw [← hu,sumaCarasV hn,Fin.sum_univ_four]
  have h (i : Fin 4) : caraFisicaV hn p i ∈ soportePuntoV q ↔
      codigoCara p.1 p.2 i ∈ cuatro q.1 q.2 := by
    rw [soportePuntoV,reduce_mem,soporteCeldaV,caraFisicaV,enumeraFoto]
  have hr : caraFisicaV hn p 0 ∈ soportePuntoV q ↔ q.1 = p.1 := by
    rw [h]
    simp only [codigoCara,cuatro,idD,idA,mem_insert,mem_singleton]
    omega
  have hc : caraFisicaV hn p 1 ∈ soportePuntoV q ↔ q.2 = p.2 := by
    rw [h]
    simp only [codigoCara,cuatro,idD,idA,mem_insert,mem_singleton]
    omega
  have hd : caraFisicaV hn p 2 ∈ soportePuntoV q ↔ idD q.1 q.2 = idD p.1 p.2 := by
    rw [h,Fin.ext_iff]
    simp only [codigoCara,cuatro,idD,idA,mem_insert,mem_singleton]
    omega
  have ha : caraFisicaV hn p 3 ∈ soportePuntoV q ↔ idA q.1 q.2 = idA p.1 p.2 := by
    rw [h,Fin.ext_iff]
    simp only [codigoCara,cuatro,idD,idA,mem_insert,mem_singleton]
    omega
  simp only [hr,hc,hd,ha]

theorem cuatroEnDiagonal (hn : 0 < n) (p : PuntoV n) : comunesV p p = 4 := by
  norm_num [cuentaContactos hn]

theorem dosOblicuas {p q : PuntoV n} :
    (idD p.1 p.2 = idD q.1 q.2 ∧ idA p.1 p.2 = idA q.1 q.2) ↔ p = q := by
  constructor
  · rintro ⟨hd,ha⟩
    have h₁ := congrArg Fin.val hd
    have h₂ := congrArg Fin.val ha
    simp only [idD,idA] at h₁ h₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rintro rfl
    exact ⟨rfl,rfl⟩

def hojasContacto (hn : 0 < n) (p : PuntoV n) :=
  (hojaFis (lineasHojas hn (caraFisicaV hn p 2)),
    hojaFis (lineasHojas hn (caraFisicaV hn p 3)))

/-- Compartir una oblicua fuerza simultáneamente las dos hojas.
No se introduce un segundo factor de paridad al leer la otra oblicua. -/
theorem hojasPorContacto (hn : 0 < n) {p q : PuntoV n}
    (h : idD p.1 p.2 = idD q.1 q.2 ∨ idA p.1 p.2 = idA q.1 q.2) :
    hojasContacto hn p = hojasContacto hn q := by
  have hp : ((p.1.val:ℤ) - p.2.val) % 2 = ((q.1.val:ℤ) - q.2.val) % 2 := by
    rcases h with h|h
    · have he := congrArg Fin.val h
      simp only [idD] at he
      omega
    · have he := congrArg Fin.val h
      simp only [idA] at he
      omega
  rw [hojasContacto,hojasContacto,hojasConjuntasV,hojasConjuntasV,hp]

def fibraOblicua (F : Fin n → Fin n → Fin (2*n)) (g : Fin n → Fin n → ℝ)
    (k : Fin (2*n)) : ℝ :=
  ∑ i, ∑ j, if F i j = k then g i j else 0

theorem porFamilias (hn : 0 < n) (p : PuntoV n) (g : Fin n → Fin n → ℝ) :
    (∑ q : PuntoV n, comunesV p q * g q.1 q.2) =
      (∑ j, g p.1 j) + (∑ i, g i p.2) +
      fibraOblicua idD g (idD p.1 p.2) + fibraOblicua idA g (idA p.1 p.2) := by
  have hr : (∑ q : PuntoV n, if q.1 = p.1 then g q.1 q.2 else 0) = ∑ j, g p.1 j := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp
  have hc : (∑ q : PuntoV n, if q.2 = p.2 then g q.1 q.2 else 0) = ∑ i, g i p.2 := by
    rw [Fintype.sum_prod_type]
    simp
  simp only [cuentaContactos hn,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,hr,hc]
  simp only [Fintype.sum_prod_type,fibraOblicua]

def promedioPlano (f : PuntoV n → ℝ) := (∑ p, f p)/(n:ℝ)^2

def promedioContacto (f : PuntoV n → PuntoV n → ℝ) :=
  (∑ p, ∑ q, comunesV p q * f p q)/(n:ℝ)^3

def sinCoincidencias (f : PuntoV n → PuntoV n → ℝ) :=
  (∑ p, ∑ q ∈ univ.erase p, comunesV p q * f p q)/(n:ℝ)^3

theorem pagaCoincidencias (hn : 0 < n) (f : PuntoV n → PuntoV n → ℝ) :
    (n:ℝ)*(promedioContacto f - sinCoincidencias f) =
      4*promedioPlano (fun p => f p p) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h (p : PuntoV n) :
      (∑ q, comunesV p q * f p q) - (∑ q ∈ univ.erase p, comunesV p q * f p q) = 4*f p p := by
    have he := sum_erase_add _ (fun q => comunesV p q * f p q) (mem_univ p)
    dsimp only at he
    rw [cuatroEnDiagonal hn] at he
    rw [← he,add_sub_cancel_left]
  rw [promedioContacto,sinCoincidencias,promedioPlano,← sub_div,← sum_sub_distrib]
  simp_rw [h]
  rw [← mul_sum]
  field_simp
  ring

theorem limiteCoincidencias {f : ∀ n, PuntoV n → PuntoV n → ℝ} {L : ℝ}
    (h : Tendsto (fun n => promedioPlano (fun p => f n p p)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n:ℝ)*(promedioContacto (f n) - sinCoincidencias (f n)))
      atTop (𝓝 (4*L)) := by
  apply (h.const_mul 4).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (pagaCoincidencias (by omega) (f n)).symm

/-- El margen incluye una visita por cada familia incidente. -/
def margenContacto (g : Fin n → Fin n → ℝ) (p : PuntoV n) :=
  (1/(n:ℝ))*(∑ q : PuntoV n, comunesV p q * g q.1 q.2)

theorem mediaPorMargen (hn : 0 < n) (r : Fin n → Fin n → ℝ) (X : MatV n) :
    mediaTresV r X = promedioPlano (fun p =>
      3*factorParV r X p (21/4) * margenContacto (fun i j => (r i j)^2) p) := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [mediaTresV,promedioPlano,sum_div,sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [margenContacto,mul_sum,mul_sum,sum_div,sum_div]
  refine sum_congr rfl fun q _ => ?_
  unfold piezaTresV
  field_simp
  ring

theorem cotaPromedioPlano (hn : 0 < n) {g f : PuntoV n → ℝ} {B : ℝ}
    (h : ∀ p, |g p - f p| ≤ B) : |promedioPlano g - promedioPlano f| ≤ B := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [promedioPlano,promedioPlano,← sub_div,abs_div,
    abs_of_pos (show 0 < (n:ℝ)^2 by positivity),div_le_iff₀ (by positivity),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => h p).trans_eq ?_)
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  ring

theorem precioMargen (hn : 0 < n) {g h f : PuntoV n → ℝ} {B δ : ℝ}
    (hf : ∀ p, |f p| ≤ B) (hg : ∀ p, |g p - h p| ≤ δ) :
    |promedioPlano (fun p => f p * g p) - promedioPlano (fun p => f p * h p)| ≤ B*δ := by
  apply cotaPromedioPlano hn
  intro p
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (hf p) (hg p) (abs_nonneg _) ((abs_nonneg _).trans (hf p))

/-- El mismo término de contacto expresado con las cuatro componentes
del margen agrupadas en lugar de una suma libre sobre pares. -/
theorem contactoCuatroMargenes (hn : 0 < n) (r : Fin n → Fin n → ℝ) (X : MatV n) :
    let g := fun i j => (r i j)^2
    mediaTresV r X = promedioPlano (fun p =>
      3*factorParV r X p (21/4) * ((1/(n:ℝ)) *
        ((∑ j, g p.1 j) + (∑ i, g i p.2) +
          fibraOblicua idD g (idD p.1 p.2) + fibraOblicua idA g (idA p.1 p.2)))) := by
  rw [mediaPorMargen hn]
  simp only [margenContacto,porFamilias hn _ (fun i j => (r i j)^2)]

end
end ReinasDiscos
