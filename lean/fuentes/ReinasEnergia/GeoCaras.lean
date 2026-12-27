import ReinasEnergia.GeoCentro
import ReinasEnergia.Base

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable {n : ℕ}

theorem geoMedio (i : Fin n) : medio i ∈ Set.Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  unfold medio
  exact ⟨by positivity,(div_le_iff₀ hn).mpr (by linarith)⟩

theorem geoMedioIny (hn : 0 < n) : Function.Injective (@medio n) := by
  intro i j hij
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h := add_right_cancel ((div_left_inj' hn').mp hij)
  exact Fin.ext (by exact_mod_cast h)

def PasaGeo (X Y : ℝ) (x : Linea) := ax x.1 * X + ay x.1 * Y = x.2

theorem geo3val : (3:Fin 6).val = 3 := rfl
theorem geo4val : (4:Fin 6).val = 4 := rfl
theorem geo5val : (5:Fin 6).val = 5 := rfl

theorem geoCara (i j : Fin n) (a : Fin 4) :
    LineaDiscreta n (caras i j a) ∧ geoId (caras i j a).1 = a ∧
      PasaGeo (medio i) (medio j) (caras i j a) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have ht : j.val ≤ n + i.val := by omega
  have hd : ((idD i j).val:ℝ) / n - 1 = medio i - medio j := by
    simp only [idD, Nat.cast_sub ht, Nat.cast_add, medio]
    field_simp
    ring
  have ha : ((idA i j).val:ℝ) / n = medio i + medio j := by
    simp only [idA, Nat.cast_add, Nat.cast_one, medio]
    ring
  fin_cases a
  · exact ⟨by exact ⟨i,rfl⟩,rfl,by norm_num [PasaGeo,caras,ax,ay]⟩
  · exact ⟨by exact ⟨j,rfl⟩,rfl,by norm_num [PasaGeo,caras,ax,ay]⟩
  · change LineaDiscreta n (linD n (idD i j)) ∧ geoId (linD n (idD i j)).1 = 2 ∧
        PasaGeo _ _ (linD n (idD i j))
    have bd : -(n:ℤ) < (idD i j).val - (n:ℤ) ∧
        (idD i j).val - (n:ℤ) < n := by unfold idD; dsimp; omega
    have e : ((idD i j).val:ℝ)/n-1 = ((((idD i j).val:ℤ)-n:ℤ):ℝ)/n := by
      push_cast
      field_simp
    unfold linD
    split <;> refine ⟨?_,rfl,?_⟩
    · refine ⟨(idD i j).val - (n:ℤ),bd,?_,e⟩
      norm_num; omega
    · norm_num [PasaGeo,ax,ay,geo3val,geo4val,geo5val]; linarith
    · refine ⟨(idD i j).val - (n:ℤ),bd,?_,e⟩
      norm_num; omega
    · norm_num [PasaGeo,ax,ay,geo3val,geo4val,geo5val]; linarith
  · change LineaDiscreta n (linA n (idA i j)) ∧ geoId (linA n (idA i j)).1 = 3 ∧
        PasaGeo _ _ (linA n (idA i j))
    have ba : (0:ℤ) < (idA i j).val ∧ ((idA i j).val:ℤ) < 2*n := by
      unfold idA; dsimp; omega
    unfold linA
    split <;> refine ⟨?_,rfl,?_⟩
    · refine ⟨((idA i j).val:ℤ),ba,?_,by simp only [Int.cast_natCast]⟩
      norm_num; omega
    · norm_num [PasaGeo,ax,ay,geo3val,geo4val,geo5val]; linarith
    · refine ⟨((idA i j).val:ℤ),ba,?_,by simp only [Int.cast_natCast]⟩
      norm_num; omega
    · norm_num [PasaGeo,ax,ay,geo3val,geo4val,geo5val]; linarith

theorem geoAx {i j : Fin 6} (h : geoId i = geoId j) :
    ax i = ax j ∧ ay i = ay j := by
  fin_cases i <;> fin_cases j <;> first | exact ⟨rfl,rfl⟩ | (norm_num [geoId] at h <;> contradiction)

theorem geoRestituye (i j : Fin n) {x : Linea} (hx : LineaDiscreta n x)
    (h : PasaGeo (medio i) (medio j) x) : caras i j (geoId x.1) = x := by
  let y := caras i j (geoId x.1)
  obtain ⟨hy,he,ht⟩ : LineaDiscreta n y ∧ geoId y.1 = geoId x.1 ∧
      PasaGeo (medio i) (medio j) y := geoCara i j _
  have eq : y.2 = x.2 := by
    rw [← show ax y.1 * medio i + ay y.1 * medio j = y.2 from ht,
      (geoAx he).1,(geoAx he).2]
    exact h
  refine Prod.ext (show y.1 = x.1 from ?_) eq
  apply Fin.ext
  have diff : y.1.val ≥ 2 ∧ x.1.val ≥ 2 ∧
      (y.1.val < 4 ↔ x.1.val < 4) ∨ y.1.val = x.1.val := by
    unfold geoId at he
    split_ifs at he <;> simp only [Fin.ext_iff] at he <;> norm_num at he <;> omega
  rcases diff with ⟨a,b,c⟩|q
  · rw [LineaDiscreta,if_neg (not_lt_of_ge b)] at hx
    rw [LineaDiscreta,if_neg (not_lt_of_ge a)] at hy
    obtain ⟨k,_,pk,ek⟩ := hx
    obtain ⟨l,_,pl,el⟩ := hy
    have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    have hl : l = k := by
      exact_mod_cast (div_left_inj' hn.ne').mp (el.symm.trans (eq.trans ek))
    omega
  · exact q

theorem geoEnlace (i j : Fin n) {a b : Fin 4} (h : a ≠ b) :
    enlace (caras i j a).1 (caras i j b).1 := by
  have hp : (((idD i j).val:ℤ)-n)%2 = 0 ↔ (idA i j).val % 2 ≠ 0 := by
    unfold idA idD; dsimp; omega
  by_cases he : (idA i j).val%2 = 0
  · have ho := mt hp.mp (not_not.mpr he)
    fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | norm_num [caras,linD,linA,he,ho,enlace,detL,ax,ay,geo3val,geo4val,geo5val]
  · have ho := hp.mpr he
    fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | norm_num [caras,linD,linA,he,ho,enlace,detL,ax,ay,geo3val,geo4val,geo5val]

theorem geoSol {x y : Linea} (h : enlace x.1 y.1) {X Y : ℝ}
    (hx : PasaGeo X Y x) (hy : PasaGeo X Y y) :
    puntoX (recta x y.1) y.2 = X ∧ puntoY (recta x y.1) y.2 = Y := by
  have hd := h.1
  unfold PasaGeo at hx hy
  simp only [puntoX,puntoY,ReinasOperador.recta,← hx,← hy]
  constructor <;> field_simp <;> unfold detL <;> ring

theorem geoInter (i j : Fin n) {a b : Fin 4} (h : a ≠ b) :
    puntoX (recta (caras i j a) (caras i j b).1) (caras i j b).2 = medio i ∧
    puntoY (recta (caras i j a) (caras i j b).1) (caras i j b).2 = medio j :=
  geoSol (geoEnlace i j h) (geoCara i j a).2.2 (geoCara i j b).2.2

theorem geoAct (i j : Fin n) {a b : Fin 4} (h : a ≠ b) :
    (caras i j b).2 ∈ activo (caras i j a) (caras i j b).1 := by
  refine ⟨geoEnlace i j h, ?_⟩
  unfold dentro
  rw [(geoInter i j h).1,(geoInter i j h).2]
  exact ⟨geoMedio i,geoMedio j⟩

end
end ReinasEnergia
