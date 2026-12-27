import ReinasMalla.Campo

/-! # Núcleos entre líneas físicas: producto normalizado y matriz de cruces. Sólo usa la ley de la suma. -/
namespace ReinasMalla
open Finset ReinasCoste
noncomputable section
open scoped Classical

variable {S : ℕ} {A B : ∀ n, Matrix (LinFis n) (LinFis n) ℝ}

/-- Núcleo manso de nivel S, familia a familia. -/
def NM (S : ℕ) (A : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) : Prop :=
  ∀ F F', MansaS S (nucleoZ (fun n => nucleoDe (A n)) F F')

theorem NM.mas (hA : NM S A) (hB : NM S B) : NM S fun n => A n + B n := fun F F' =>
  ((hA F F').mas (hB F F')).igual fun n _ x => by
    rw [nucleoZ_de,nucleoZ_de,nucleoZ_de]; split_ifs <;> simp

theorem NM.escala (hA : NM S A) (c : ℝ) : NM S fun n => c • A n := fun F F' =>
  ((hA F F').escala c).igual fun n _ x => by
    rw [nucleoZ_de,nucleoZ_de]; split_ifs <;> simp

theorem NM.escalaH (hA : NM S A) (k : ℕ) : NM S fun n => (1/(n:ℝ))^k • A n := fun F F' =>
  ((mansaPot k).por (hA F F')).igual fun n _ x => by
    rw [nucleoZ_de,nucleoZ_de]; split_ifs <;> simp

theorem NM.menos (hA : NM S A) (hB : NM S B) : NM S fun n => A n - B n :=
  fun F F' => ((hA.mas (hB.escala (-1))) F F').igual fun n _ x => by simp [sub_eq_add_neg]

theorem NM.suma {ι : Type} (s : Finset ι) {u : ι → ∀ n, Matrix (LinFis n) (LinFis n) ℝ}
    (h : ∀ i ∈ s, NM S (u i)) : NM S fun n => ∑ i ∈ s, u i n := by
  induction s using Finset.induction_on with
  | empty => exact fun F F' => (mansaCte 0).igual fun n _ x => by rw [nucleoZ_de]; simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).mas (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Basta aproximar cada entrada con error O(n^(-S)) desde un tamaño. -/
theorem NM.aprox (hA : NM S A) {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h : ∀ n ≥ N, 0 < n → ∀ a b, |B n a b - A n a b| ≤ C/(n:ℝ)^S) : NM S B := fun F F' =>
  (hA F F').aprox fun _ => ⟨C,N,hC,fun n hn hp x _ => by
    rw [nucleoZ_de,nucleoZ_de]
    split_ifs
    · exact h n hn hp _ _
    · simpa using div_nonneg hC (by positivity : (0:ℝ) ≤ (n:ℝ)^S)⟩

theorem sumaLineas {n : ℕ} (g : Fam × ℤ → ℝ) :
    ∑ l : LinFis n, g l.val = ∑ F, ∑ v ∈ lineasFis n F, g (F,v) := by
  rw [Finset.sum_coe_sort (todasFis n) g,todasFis,sum_biUnion]
  · refine sum_congr rfl fun F _ => sum_image fun a _ b _ h => (Prod.mk.inj h).2
  · intro F _ F' _ h
    refine disjoint_left.mpr fun l h1 h2 => h ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp h1
    obtain ⟨b,_,e⟩ := mem_image.mp h2
    exact (Prod.mk.inj e).1.symm

/-- Producto normalizado: h por el producto de matrices, sin perder nivel. -/
theorem NM.por (hS : LeySuma) (hA : NM S A) (hB : NM S B) : NM S fun n => (1/(n:ℝ)) • (A n * B n) := by
  intro F F'
  let f (G : Fam) (n : ℕ) (y : Option Bool → ℤ) : ℝ :=
    nucleoZ (fun n => nucleoDe (A n)) F G n (fun b => if b then y none else y (some false)) *
      nucleoZ (fun n => nucleoDe (B n)) G F' n (fun b => if b then y (some true) else y none)
  have hf (G : Fam) : MansaS S (f G) := by
    refine MansaS.por ?_ ?_
    · exact ((hA F G).renombra fun b => if b then none else some false).igual fun n _ y => by
        congr 1; funext b; cases b <;> rfl
    · exact ((hB G F').renombra fun b => if b then some true else none).igual fun n _ y => by
        congr 1; funext b; cases b <;> rfl
  refine (MansaS.suma univ fun G _ => hS (hf G) 2).igual fun n hn x => ?_
  have e (G : Fam) : sumaCaja 2 (f G) n x = (1/(n:ℝ)) * ∑ v ∈ lineasFis n G,
      nucleoDe (A n) (F,x false) (G,v) * nucleoDe (B n) (G,v) (F',x true) := by
    unfold sumaCaja
    congr 1
    symm
    refine sum_subset (fun v hv => cajaLinea hn G hv) fun v _ hv => ?_
    have : nucleoDe (A n) (F,x false) (G,v) = 0 := by
      unfold nucleoDe
      rw [dif_neg fun h => hv (enTodas.mp h.2)]
    change nucleoDe (A n) (F,x false) (G,v) * _ = 0
    rw [this,zero_mul]
  simp only [e]
  rw [← mul_sum,← sumaLineas fun l => nucleoDe (A n) (F,x false) l * nucleoDe (B n) l (F',x true),nucleoZ_de]
  split_ifs with h
  · rw [Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    unfold nucleoDe
    rw [dif_pos ⟨enTodas.mpr h.1,l.2⟩,dif_pos ⟨l.2,enTodas.mpr h.2⟩]
  · symm
    refine mul_eq_zero_of_right _ (sum_eq_zero fun l _ => ?_)
    unfold nucleoDe
    by_cases a : (F,x false) ∈ todasFis n
    · rw [dif_neg fun c : _ ∧ (F',x true) ∈ todasFis n => h ⟨enTodas.mp a,enTodas.mp c.2⟩,mul_zero]
    · rw [dif_neg fun c : (F,x false) ∈ todasFis n ∧ _ => a c.1,zero_mul]

/-- Potencias normalizadas. -/
theorem NM.potencia (hS : LeySuma) (hA : NM S A) (k : ℕ) : NM S fun n => (1/(n:ℝ))^k • A n^(k+1) := by
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    have e : (fun n : ℕ => (1/(n:ℝ))^(k+1) • A n^(k+1+1)) =
        fun n : ℕ => (1/(n:ℝ)) • (A n * ((1/(n:ℝ))^k • A n^(k+1))) := by
      funext n
      rw [Matrix.mul_smul,smul_smul,← pow_succ' (A n),← pow_succ' (1/(n:ℝ))]
    rw [e]
    exact hA.por hS ih

/-! ## La matriz de cruces -/

/-- La casilla común a dos líneas de familias distintas. Sus coordenadas, por m + 1, son formas enteras de
las dos etiquetas; m = 1 sólo entre las dos oblicuas. -/
def cruza : Fam → Fam → Option (ℕ × Cambio Bool Bool)
  | .R, .C => some (0,⟨fun b => if b then lee1 true else lee1 false,0,0⟩)
  | .C, .R => some (0,⟨fun b => if b then lee1 false else lee1 true,0,0⟩)
  | .R, .D => some (0,⟨fun b => if b then lee1 false - lee1 true else lee1 false,0,0⟩)
  | .D, .R => some (0,⟨fun b => if b then lee1 true - lee1 false else lee1 true,0,0⟩)
  | .R, .A => some (0,⟨fun b => if b then lee1 true - lee1 false else lee1 false,0,0⟩)
  | .A, .R => some (0,⟨fun b => if b then lee1 false - lee1 true else lee1 true,0,0⟩)
  | .C, .D => some (0,⟨fun b => if b then lee1 false else lee1 false + lee1 true,0,0⟩)
  | .D, .C => some (0,⟨fun b => if b then lee1 true else lee1 false + lee1 true,0,0⟩)
  | .C, .A => some (0,⟨fun b => if b then lee1 false else lee1 true - lee1 false,0,0⟩)
  | .A, .C => some (0,⟨fun b => if b then lee1 true else lee1 false - lee1 true,0,0⟩)
  | .D, .A => some (1,⟨fun b => if b then lee1 true - lee1 false else lee1 false + lee1 true,0,0⟩)
  | .A, .D => some (1,⟨fun b => if b then lee1 false - lee1 true else lee1 false + lee1 true,0,0⟩)
  | _, _ => none

theorem cruzaNada {F F' : Fam} : cruza F F' = none ↔ F = F' := by
  cases F <;> cases F' <;> simp [cruza]

theorem cruzaPunto {F F' : Fam} {m : ℕ} {s : Cambio Bool Bool} (h : cruza F F' = some (m,s)) (n : ℕ)
    (x : Bool → ℤ) (i j : ℤ) : (x false = idx F i j ∧ x true = idx F' i j) ↔
      ((m:ℤ)+1) * i = s.forma n x false ∧ ((m:ℤ)+1) * j = s.forma n x true := by
  cases F <;> cases F' <;> simp only [cruza,reduceCtorEq,Option.some.injEq,Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;>
    simp only [Cambio.forma,afin,Bool.false_eq_true,if_false,if_true,Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,
      sum_sub_distrib,sum_add_distrib,suma1,Pi.zero_apply,zero_mul,add_zero,idx] <;>
    push_cast <;> constructor <;> rintro ⟨a,b⟩ <;> constructor <;> omega

variable {T : ∀ n, Fin n → Fin n → ℝ}

/-- El cruce de dos líneas es la tabla leída en su casilla común, y cero si no la hay. -/
theorem cruceLee {F F' : Fam} {m : ℕ} {s : Cambio Bool Bool} (h : cruza F F' = some (m,s)) {n : ℕ} (hn : 0 < n)
    (x : Bool → ℤ) : (n:ℝ) * cruceFis n (fun i j => T n i j / n) (F,x false) (F',x true) =
      s.lee m (tablaZ T) n x := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hF : F ≠ F' := fun e => by rw [cruzaNada.mpr e] at h; cases h
  have hq : ((m:ℤ)+1) ≠ 0 := by positivity
  have hd (e : Fin n × Fin n) : delta (F,x false) (lineaC n F e) * delta (F',x true) (lineaC n F' e) =
      if ((m:ℤ)+1) * (e.1:ℤ) = s.forma n x false ∧ ((m:ℤ)+1) * (e.2:ℤ) = s.forma n x true then 1 else 0 := by
    rw [← if_congr (cruzaPunto h n x e.1 e.2) rfl rfl]
    unfold delta lineaC
    simp only [Prod.mk.injEq,true_and]
    by_cases a : x false = idx F e.1 e.2 <;> by_cases b : x true = idx F' e.1 e.2 <;> simp [a,b]
  unfold cruceFis
  rw [if_neg hF,mul_sum]
  simp only [mul_assoc,hd]
  unfold Cambio.lee
  by_cases hc : ∃ e : Fin n × Fin n,
      ((m:ℤ)+1) * (e.1:ℤ) = s.forma n x false ∧ ((m:ℤ)+1) * (e.2:ℤ) = s.forma n x true
  · obtain ⟨e,h1,h2⟩ := hc
    rw [sum_eq_single e,if_pos ⟨h1,h2⟩,if_pos]
    · have e1 : (fun w => s.forma n x w / ((m:ℤ)+1)) = fun b => if b then (e.2:ℤ) else (e.1:ℤ) := by
        funext b
        cases b
        · simp only [Bool.false_eq_true,if_false]; rw [← h1,Int.mul_ediv_cancel_left _ hq]
        · simp only [if_true]; rw [← h2,Int.mul_ediv_cancel_left _ hq]
      rw [e1,mul_one,mul_div_cancel₀ _ hp]
      have a1 := e.1.isLt
      have a2 := e.2.isLt
      unfold tablaZ
      rw [dif_pos (by simp)]
      simp
    · intro w; cases w
      · exact ⟨_,h1.symm⟩
      · exact ⟨_,h2.symm⟩
    · intro e' _ hne
      rw [if_neg,mul_zero,mul_zero]
      rintro ⟨h3,h4⟩
      refine hne (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
      · exact_mod_cast mul_left_cancel₀ hq (h3.trans h1.symm)
      · exact_mod_cast mul_left_cancel₀ hq (h4.trans h2.symm)
    · exact fun h => absurd (mem_univ _) h
  · rw [sum_eq_zero fun e _ => by rw [if_neg fun a => hc ⟨e,a⟩,mul_zero,mul_zero]]
    split_ifs with hdv
    · unfold tablaZ
      rw [dif_neg]
      rintro ⟨⟨a,b⟩,c,d⟩
      dsimp only at a b c d
      refine hc ⟨(⟨(s.forma n x false / ((m:ℤ)+1)).toNat,by omega⟩,
        ⟨(s.forma n x true / ((m:ℤ)+1)).toNat,by omega⟩),?_,?_⟩
      · simp only [Int.toNat_of_nonneg a]; exact Int.mul_ediv_cancel' (hdv false)
      · simp only [Int.toNat_of_nonneg c]; exact Int.mul_ediv_cancel' (hdv true)
    · rfl

/-- n H_n es un núcleo manso si la tabla lo es, sin sumar ninguna etiqueta. -/
theorem mansaCruces (hT : MansaN (tablaZ T)) : NM S fun n => (n:ℝ) • matH n fun i j => T n i j / n := by
  intro F F'
  have hd : MansaS S (dosLineas F F') := by
    refine MansaS.por ?_ ?_
    · exact (mansaRegion (atomosLinea F false)).igual fun n _ x => if_congr (valeLinea F false n x).symm rfl rfl
    · exact (mansaRegion (atomosLinea F' true)).igual fun n _ x => if_congr (valeLinea F' true n x).symm rfl rfl
  have key (f : ℕ → (Bool → ℤ) → ℝ) (hf : MansaS S f)
      (e : ∀ n : ℕ, 0 < n → ∀ x, (n:ℝ) * cruceFis n (fun i j => T n i j / n) (F,x false) (F',x true) = f n x) :
      MansaS S (nucleoZ (fun n => nucleoDe ((n:ℝ) • matH n fun i j => T n i j / n)) F F') := by
    refine (hd.por (hf.mas (mansaCte (signoAx F * signoAx F' / 2)))).igual fun n hn x => ?_
    have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [nucleoZ_de (fun n => (n:ℝ) • matH n fun i j => T n i j / n),← e n hn x]
    split_ifs with h
    · rw [dosUno h,one_mul,Matrix.smul_apply,matH,Matrix.of_apply,HFis,smul_eq_mul,mul_add]
      congr 1
      simp only [proyFis]; field_simp; ring
    · rw [dosCero h,zero_mul]
  cases h : cruza F F' with
  | none =>
    refine key _ (mansaCte 0) fun n _ x => ?_
    rw [cruceFis,if_pos (cruzaNada.mp h),mul_zero]
  | some p =>
    obtain ⟨m,s⟩ := p
    exact key _ ((hT S).lee s m) fun n hn x => cruceLee h hn x

end
end ReinasMalla
