import ReinasNewton.ControlMeta
import ReinasNewton.Lineas
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

theorem divisorPos (b : CorteD) : 0 < b.d := lt_of_le_of_lt (Nat.zero_le _) b.menor

theorem fraccionD (b : CorteD) (h : b.d ∣ n) :
    b.d * b.salto n = b.a*n := by
  rw [CorteD.salto,mul_left_comm,Nat.mul_div_cancel' h]

theorem habilita (b : CorteD) (hn : 0 < n) (h : b.d ∣ n) : b.lado n := by
  refine ⟨hn,h,?_⟩
  apply (Nat.mul_lt_mul_left (divisorPos b)).mp
  rw [fraccionD b h]
  exact Nat.mul_lt_mul_of_pos_right b.menor hn

theorem largoD (b : CorteD) (h : b.lado n) :
    b.malla.ini n = 0 ∧ b.malla.cuenta n = n-b.salto n := by
  have hd : 0 < (b.d:ℤ) := by exact_mod_cast divisorPos b
  have eq : (b.d:ℤ)*b.salto n = b.a*(n:ℤ) := by exact_mod_cast fraccionD b h.2.1
  have h0 : b.malla.ini n = 0 := by
    unfold Malla.ini CorteD.malla
    dsimp only
    have ht : (0*(n:ℤ)-b.d)/(2*b.d) = -1 :=
      (Int.ediv_eq_iff_of_pos (by omega : (0:ℤ) < 2*b.d)).mpr (by constructor <;> omega)
    rw [ht];decide
  have h1 : b.malla.fin n = (n:ℤ) - b.salto n := by
    unfold Malla.fin CorteD.malla
    dsimp only
    rw [← eq_sub_iff_add_eq]
    apply (Int.ediv_eq_iff_of_pos (by omega : (0:ℤ) < 2*b.d)).mpr
    constructor <;> nlinarith only [eq,hd]
  refine ⟨h0,?_⟩
  rw [Malla.cuenta,h0,h1,sub_zero]
  omega

theorem seccionD (b : CorteD) : RacionalL b.L ∧ EnTablero b.malla b.L := by
  have hd : 0 < (b.d:ℝ) := by exact_mod_cast divisorPos b
  have hh : b.x ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by unfold CorteD.x;positivity, (div_le_iff₀ hd).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast b.menor.le
  constructor
  · refine ⟨⟨b.d,b.a,b.d,by exact_mod_cast divisorPos b,?_,?_⟩,
      ⟨1,0,1,by decide,?_,?_⟩⟩ <;> norm_num [CorteD.L,CorteD.x,hd.ne']
  intro t ht
  have he : b.malla.de = 1 - b.x := by
    unfold Malla.de CorteD.malla CorteD.x
    push_cast; field_simp; ring
  rw [Set.mem_Icc,he,show b.malla.iz = 0 by simp [Malla.iz,CorteD.malla]] at ht
  simp only [CorteD.L,Set.mem_Icc,one_mul,add_zero]
  exact ⟨⟨add_nonneg ht.1 hh.1,by linarith only [ht.2]⟩,ht.1,by linarith only [ht.2,hh.1]⟩


theorem mediaD (b : CorteD) (h : b.lado n) :
    (b.salto n:ℝ)/n = b.x := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.1
  have hd : (0:ℝ) < b.d := by exact_mod_cast divisorPos b
  rw [CorteD.x,div_eq_div_iff hn.ne' hd.ne',mul_comm]
  exact_mod_cast fraccionD b h.2.1

theorem sobreD (b : CorteD) (h : b.lado n) (i j : Fin n) :
    idD i j = b.et h ↔ i.val = j.val + b.salto n := by
  rw [Fin.ext_iff]
  simp only [idD,CorteD.et]
  omega

theorem mallaD : LeyMallaD := by
  intro b F n h
  have hn : (0:ℝ) < n := by exact_mod_cast h.1
  have hd : (0:ℝ) < b.d := by exact_mod_cast divisorPos b
  obtain ⟨h0,hm⟩ := largoD b h
  constructor
  · simp only [CorteD.et,nd,Nat.cast_add,add_div,div_self hn.ne',mediaD b h]
    ring
  have ho : b.malla.inicio n = ((1:ℝ)/2)/n := by
    rw [Malla.inicio,h0]
    simp only [CorteD.malla,Int.cast_zero,zero_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    field_simp; ring
  rw [sumaD,Malla.suma,hm]
  apply congrArg (fun z : ℝ => z/n)
  rw [← Fintype.sum_prod_type' (fun i j => if idD i j = b.et h then peso F i j else 0)]
  rw [← sum_filter]
  refine sum_bij (fun ij _ => ij.2.val) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hij
    have hh : i.val = j.val+b.salto n := (sobreD b h i j).mp (mem_filter.mp hij).2
    simp only [mem_range]
    omega
  · rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl hl
    have hi := (sobreD b h i j).mp (mem_filter.mp hij).2
    have hk := (sobreD b h k l).mp (mem_filter.mp hkl).2
    change j.val = l.val at hl
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hl)
  · intro t ht
    have ht' := mem_range.mp ht
    have := h.2.2
    refine ⟨(⟨t+b.salto n,by omega⟩,⟨t,by omega⟩),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact (sobreD b h _ _).mpr rfl
  · rintro ⟨i,j⟩ hij
    have hi := (sobreD b h i j).mp (mem_filter.mp hij).2
    have hj : b.malla.inicio n + (j.val:ℝ)/n = medio j := by
      rw [ho,medio,← add_div,add_comm]
    have hij' : medio j + b.x = medio i := by
      rw [← mediaD b h,medio,medio,hi,← add_div,Nat.cast_add]
      ring
    simp only [ReinasTaylor.densidad,CorteD.L,hj,one_mul,add_zero,hij',peso]

end
end ReinasNewton
