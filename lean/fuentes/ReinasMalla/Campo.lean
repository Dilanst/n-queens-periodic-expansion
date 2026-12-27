import ReinasMalla.Diagrama

/-! # Del núcleo de la inversa al campo de los tableros. Demostrado, sin leyes. -/
namespace ReinasMalla
open Finset ReinasCoste
noncomputable section
open scoped Classical

theorem enTodas {n : ℕ} {F : Fam} {v : ℤ} : (F,v) ∈ todasFis n ↔ v ∈ lineasFis n F := by
  simp [todasFis]

variable {T : ∀ n, Fin n → Fin n → ℝ}

/-- Las dos etiquetas son líneas físicas. -/
def dosLineas (F F' : Fam) (n : ℕ) (x : Bool → ℤ) : ℝ :=
  (if x false ∈ lineasFis n F then 1 else 0) * (if x true ∈ lineasFis n F' then 1 else 0)

theorem mansaDos (F F' : Fam) : Mansa (dosLineas F F') := (mansaLinea F false).por (mansaLinea F' true)

theorem nucleoZ_de (M : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) (F F' : Fam) (n : ℕ) (x : Bool → ℤ) :
    nucleoZ (fun n => nucleoDe (M n)) F F' n x = if h : x false ∈ lineasFis n F ∧ x true ∈ lineasFis n F' then
      M n ⟨(F,x false),enTodas.mpr h.1⟩ ⟨(F',x true),enTodas.mpr h.2⟩ else 0 := by
  change (if h : (F,x false) ∈ todasFis n ∧ (F',x true) ∈ todasFis n then
    M n ⟨(F,x false),h.1⟩ ⟨(F',x true),h.2⟩ else 0) = _
  by_cases h : x false ∈ lineasFis n F ∧ x true ∈ lineasFis n F'
  · rw [dif_pos h,dif_pos ⟨enTodas.mpr h.1,enTodas.mpr h.2⟩]
  · rw [dif_neg h,dif_neg fun h1 => h ⟨enTodas.mp h1.1,enTodas.mp h1.2⟩]

theorem dosUno {F F' : Fam} {n : ℕ} {x : Bool → ℤ} (h : x false ∈ lineasFis n F ∧ x true ∈ lineasFis n F') :
    dosLineas F F' n x = 1 := by rw [dosLineas,if_pos h.1,if_pos h.2,mul_one]

theorem dosCero {F F' : Fam} {n : ℕ} {x : Bool → ℤ} (h : ¬(x false ∈ lineasFis n F ∧ x true ∈ lineasFis n F')) :
    dosLineas F F' n x = 0 := by
  unfold dosLineas
  by_cases a : x false ∈ lineasFis n F
  · rw [if_neg fun b => h ⟨a,b⟩,mul_zero]
  · rw [if_neg a,zero_mul]

/-- La delta de dos líneas de familias fijas. -/
def igualZ (F F' : Fam) (_ : ℕ) (x : Bool → ℤ) : ℝ := delta (F,x false) (F',x true)

theorem mansaIgual (F F' : Fam) : Mansa (igualZ F F') :=
  (mansaDelta F F' (lee1 false) (lee1 true)).igual fun n _ x => by rw [suma1,suma1]; rfl

/-- El campo es χχ'(proyector + delta) menos la inversa. -/
theorem campoDeInversa (F F' : Fam) (n : ℕ) (x : Bool → ℤ) :
    nucleoZ (fun n => campoFis n fun i j => T n i j / n) F F' n x =
      dosLineas F F' n x * (signoAx F * signoAx F' * (1/2) * (1/(n:ℝ))^1 + igualZ F F' n x) -
        nucleoZ (inversaFis T) F F' n x := by
  unfold campoFis inversaFis
  rw [nucleoZ_de (fun n => matE n + 1 - (1 + matH n fun i j => T n i j / n)⁻¹),
    nucleoZ_de (fun n => (1 + matH n fun i j => T n i j / n)⁻¹)]
  split_ifs with h
  · rw [dosUno h,one_mul,Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply]
    congr 2
    · simp only [matE,Matrix.of_apply,proyFis]; ring
    · simp only [igualZ,delta,Subtype.mk.injEq]
  · rw [dosCero h]; ring

theorem mansaCampo (h : ∀ F F', Mansa (nucleoZ (inversaFis T) F F')) (F F' : Fam) :
    Mansa (nucleoZ (fun n => campoFis n fun i j => T n i j / n) F F') :=
  (((mansaDos F F').por (((mansa_h 1).escala (signoAx F * signoAx F' * (1/2))).mas (mansaIgual F F'))).menos
    (h F F')).igual fun n _ x => campoDeInversa F F' n x

/-- La inversa es χχ'·delta más h por el resto. -/
theorem inversaDeResto (F F' : Fam) {n : ℕ} (hn : 0 < n) (x : Bool → ℤ) :
    nucleoZ (inversaFis T) F F' n x =
      dosLineas F F' n x * igualZ F F' n x + (1/(n:ℝ))^1 * nucleoZ (restoFis T) F F' n x := by
  unfold inversaFis restoFis
  rw [nucleoZ_de (fun n => (1 + matH n fun i j => T n i j / n)⁻¹),
    nucleoZ_de (fun n => (n:ℝ) • ((1 + matH n fun i j => T n i j / n)⁻¹ - 1))]
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  split_ifs with h
  · rw [dosUno h,one_mul,Matrix.smul_apply,Matrix.sub_apply,Matrix.one_apply,smul_eq_mul,pow_one,one_div,
      inv_mul_cancel_left₀ hp]
    simp only [igualZ,delta,Subtype.mk.injEq]
    ring
  · rw [dosCero h]; ring

theorem mansaInversa (h : ∀ F F', MansaN (nucleoZ (restoFis T) F F')) (F F' : Fam) :
    Mansa (nucleoZ (inversaFis T) F F') :=
  (((mansaDos F F').por (mansaIgual F F')).mas ((mansa_h 1).por (h F F').mansa)).igual
    fun _ hn x => inversaDeResto F F' hn x

end
end ReinasMalla
