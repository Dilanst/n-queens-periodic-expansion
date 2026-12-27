import ReinasTercero.DoceValorC

/-! # La parte principal de las doce parejas, séptima parte: la suma explícita del cuadrado del paso

La suma de c (3 s/n)² en la región es un polinomio en 1/n en cada clase módulo tres. Los términos de orden cero
y uno son comunes, y en el de orden dos sale −c (1 − w/3)/3 por χ₃. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasExistencia
noncomputable section
open scoped Classical

variable {w ε : ℤ} {τ : Bool} {a b : Fin 4 → ℤ} {L : List (Cara Bool)}

/-- 1/n² sólo ve la paridad. -/
theorem dv_inverso : Pares 3 fun n => 1/(n:ℝ)^2 := by
  refine ⟨1,4,1,by norm_num,fun n _ hn => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have e : dif2 (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) n = -(4*(n:ℝ)+4)/((n:ℝ)^2*((n:ℝ)+2)^2) := by
    simp only [dif2]; push_cast; field_simp; ring
  rw [Function.iterate_one,e,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 4*(n:ℝ)+4),
    abs_of_pos (by positivity : 0 < (n:ℝ)^2*((n:ℝ)+2)^2),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_pos hx 2,pow_pos hx 3,pow_pos hx 4]

/-- La suma en el paso, cerrada. -/
theorem dv_polinomio (w n : ℝ) (m : ℕ) : ∑ s ∈ range (m+1), (n-3*s)*(n-w*s)*(s:ℝ)^2 =
    n^2*(m*(m+1)*(2*m+1)/6) - (3+w)*n*(m*(m+1)/2)^2 + 3*w*(m*(m+1)*(2*m+1)*(3*m^2+3*m-1)/30) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; push_cast; ring

/-- La suma en la región es una suma en el paso: las otras dos etiquetas son libres. -/
theorem dv_sumaPaso (h : dv_Llena w a b) (hε : ε = 0 ∨ ε = 1) (c : ℝ) {n : ℕ} (hn : 0 < n) :
    (dv_red w ε τ a b L).suma 1 (dv_cuad c) n =
      9*c/(n:ℝ)^5 * ∑ s ∈ range (n/3+1), ((n:ℝ)-3*s)*((n:ℝ)-w*s)*(s:ℝ)^2 := by
  obtain ⟨W,hW,h1,h2⟩ : ∃ W : ℕ, (W:ℤ) = w ∧ 1 ≤ W ∧ W ≤ 2 := by
    rcases h.ancho with rfl | rfl
    · exact ⟨1,rfl,le_rfl,by decide⟩
    · exact ⟨2,rfl,by decide,le_rfl⟩
  subst hW
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  -- el paso cero no cuenta
  have e0 : (∑ x ∈ cajaT (Fin 3) 1 n, if (dv_red W ε τ a b L).dentro n x then dv_cuad c n x else 0) =
      ∑ x ∈ cajaT (Fin 3) 1 n, if (dv_red W 0 τ a b L).dentro n x then dv_cuad c n x else 0 := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hz : x 2 = 0
    · have : dv_cuad c n x = 0 := by simp [dv_cuad,hz]
      simp only [this,ite_self]
    · refine if_congr ?_ rfl rfl
      rw [dv_dentro,dv_dentro]
      constructor <;> rintro ⟨p,q,r⟩ <;> exact ⟨p,q,by omega⟩
  have e1 : (∑ x ∈ cajaT (Fin 3) 1 n, if (dv_red W 0 τ a b L).dentro n x then dv_cuad c n x else 0) =
      ∑ p ∈ (range (n/3+1)).sigma fun s => range (n-3*s) ×ˢ range (n-W*s), c*(3*(p.1:ℝ)/n)^2 := by
    rw [← sum_filter]
    refine sum_nbij' (fun x => ⟨(x 2).toNat,((x 0).toNat,(x 1).toNat)⟩)
      (fun p => ![(p.2.1:ℤ),(p.2.2:ℤ),(p.1:ℤ)]) (fun x hx => ?_) (fun p hp => ?_) (fun x hx => ?_)
      (fun p _ => ?_) fun x hx => ?_
    · obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩,c1⟩ := (dv_dentro x).mp (mem_filter.mp hx).2
      have e : ((W:ℤ))*x 2 = ((W*(x 2).toNat : ℕ):ℤ) := by push_cast; rw [Int.toNat_of_nonneg c1]
      rw [e] at b2
      refine mem_sigma.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩⟩ <;>
        dsimp only <;> omega
    · obtain ⟨p1,p2⟩ := mem_sigma.mp hp
      obtain ⟨p3,p4⟩ := mem_product.mp p2
      have p3 := mem_range.mp p3
      have p4 := mem_range.mp p4
      have hd : (dv_red W 0 τ a b L).dentro n ![(p.2.1:ℤ),(p.2.2:ℤ),(p.1:ℤ)] := by
        refine (dv_dentro _).mpr ⟨⟨Int.natCast_nonneg _,?_⟩,⟨Int.natCast_nonneg _,?_⟩,Int.natCast_nonneg _⟩
        · change (p.2.1:ℤ)+3*(p.1:ℤ) < n; omega
        · change (p.2.2:ℤ)+W*(p.1:ℤ) < n
          have : ((W*p.1 : ℕ):ℤ) = W*(p.1:ℤ) := by push_cast; rfl
          omega
      exact mem_filter.mpr ⟨enCajaT.mpr fun k => mem_Icc.mpr (abs_le.mp (dv_caja h le_rfl hd k)),hd⟩
    · obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩,c1⟩ := (dv_dentro x).mp (mem_filter.mp hx).2
      funext k
      fin_cases k
      · exact Int.toNat_of_nonneg a1
      · exact Int.toNat_of_nonneg b1
      · exact Int.toNat_of_nonneg c1
    · obtain ⟨s,z,y⟩ := p
      rfl
    · obtain ⟨_,_,c1⟩ := (dv_dentro x).mp (mem_filter.mp hx).2
      have : (((x 2).toNat:ℕ):ℝ) = (x 2:ℝ) := by exact_mod_cast Int.toNat_of_nonneg c1
      simp only [dv_cuad,this]
  unfold Red.suma
  rw [e0,e1,sum_sigma,Fintype.card_fin,mul_sum,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.mp hs
  have t1 : 3*s ≤ n := by omega
  have t2 : W*s ≤ n := (Nat.mul_le_mul_right s (by omega : W ≤ 3)).trans t1
  dsimp only
  rw [sum_const,card_product,card_range,card_range,nsmul_eq_mul]
  push_cast [Nat.cast_sub t1,Nat.cast_sub t2]
  field_simp
  ring

/-- El paso al límite de la suma explícita, con error O(1/n³) y la parte de χ₃ a la vista. -/
theorem dv_cola (hw : w = 1 ∨ w = 2) (c : ℝ) {n : ℕ} (hn : 0 < n) :
    |9*c/(n:ℝ)^5 * ∑ s ∈ range (n/3+1), ((n:ℝ)-3*s)*((n:ℝ)-w*s)*(s:ℝ)^2 + c*(1-(w:ℝ)/3)/3*chi n/(n:ℝ)^2 -
      (c*(5-w)/180 + -(c*(3-w)/108)*(1/(n:ℝ)^2))| ≤ |c|/(n:ℝ)^3 := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hx1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have w1 : (1:ℝ) ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have w2 : (w:ℝ) ≤ 2 := by rcases hw with rfl | rfl <;> norm_num
  have t0 : 0 < 1/(n:ℝ) := one_div_pos.mpr hx
  have t1 : 1/(n:ℝ) ≤ 1 := by rw [div_le_one hx]; exact hx1
  rw [dv_polinomio]
  have fin {E r : ℝ} (e : E = c*r/(n:ℝ)^3) (hr : |r| ≤ 1) : |E| ≤ |c|/(n:ℝ)^3 := by
    rw [e,abs_div,abs_mul,abs_of_pos (pow_pos hx 3)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) hr) (by positivity)
  have t2 : (1/(n:ℝ))^2 ≤ 1/n := by nlinarith
  have t3 : 0 < (1/(n:ℝ))^2 := by positivity
  have hm : (3:ℝ)*((n/3:ℕ):ℝ) + ((n%3:ℕ):ℝ) = n := by exact_mod_cast Nat.div_add_mod n 3
  have hr : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rcases hr with hr | hr | hr
  · have hc : chi n = 2/3 := by
      unfold chi; rw [if_pos (by omega)]; norm_num
    rw [hr] at hm
    have hm' : ((n/3:ℕ):ℝ) = n/3 := by push_cast at hm; linarith
    refine fin (r := -(3*w/10)*(1/n)) ?_ ?_
    · rw [hc,hm']; field_simp; ring
    · rw [abs_mul,abs_neg,abs_of_nonneg (by positivity),abs_of_pos t0]
      nlinarith
  · have hc : chi n = -1/3 := by
      unfold chi; rw [if_neg (by omega)]; norm_num
    rw [hr] at hm
    have hm' : ((n/3:ℕ):ℝ) = (n-1)/3 := by push_cast at hm; linarith
    refine fin (r := (2-w)/9 - (10-w)/30*(1/n) + w/9*(1/n)^2) ?_ ?_
    · rw [hc,hm']; field_simp; ring
    · rw [abs_le]
      constructor <;> nlinarith
  · have hc : chi n = -1/3 := by
      unfold chi; rw [if_neg (by omega)]; norm_num
    rw [hr] at hm
    have hm' : ((n/3:ℕ):ℝ) = (n-2)/3 := by push_cast at hm; linarith
    refine fin (r := -((2-w)/9) - (10-w)/30*(1/n) - w/9*(1/n)^2) ?_ ?_
    · rw [hc,hm']; field_simp; ring
    · rw [abs_le]
      constructor <;> nlinarith

/-- La suma del cuadrado del paso ve la paridad y −c (1 − w/3)/3 por χ₃. -/
theorem dv_sumaCuad (h : dv_Llena w a b) (hε : ε = 0 ∨ ε = 1) (c : ℝ) : Pares 3 fun n =>
    (dv_red w ε τ a b L).suma 1 (dv_cuad c) n + c*(1-(w:ℝ)/3)/3*chi n/(n:ℝ)^2 := by
  let p : ℕ → ℝ := fun n => c*(5-w)/180 + -(c*(3-w)/108)*(1/(n:ℝ)^2)
  let q : ℕ → ℝ := fun n => 9*c/(n:ℝ)^5 * ∑ s ∈ range (n/3+1), ((n:ℝ)-3*s)*((n:ℝ)-w*s)*(s:ℝ)^2 +
    c*(1-(w:ℝ)/3)/3*chi n/(n:ℝ)^2
  have hp : Pares 3 p := (paresCte 3 _).mas (dv_inverso.escala _)
  have hq : Pares 3 fun n => q n - p n :=
    ErrorO.pares ⟨|c|,0,abs_nonneg _,fun n _ hn => dv_cola h.ancho c hn⟩
  refine (hq.mas hp).desde (N := 1) fun n hn => ?_
  rw [dv_sumaPaso h hε c hn]
  simp only [q,p]
  ring

end
end ReinasTercero
#print axioms ReinasTercero.dv_sumaCuad
