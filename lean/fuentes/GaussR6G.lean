import GaussR6F

/-! Sin sitios, los puertos de nudo son formas lineales en las dos variables gaussianas, y el funcional
es la integral que define el momento factorial. -/
namespace FilasR6.Gau
open Finset MvPolynomial
open ReinasMarca ReinasC2Radios.Wick
open ReinasCoste (pesoNudo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem formaNoNula (x : ℝ) : forma x ≠ 0 := by
  have h : (forma x).Monic := Polynomial.monic_X_add_C _
  exact h.ne_zero

theorem wickEsc (x : ℝ) (p : PolVW) : wick (escP x * p) = x * wick p := by
  change wick (Polynomial.C (Polynomial.C x) * p) = _
  unfold wick
  rw [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

/-- Los emparejamientos de formas con pendientes f son la integral de su producto. -/
theorem hafFormas {α : Type} (f : α → ℝ) (n : ℕ) : ∀ l : List α, l.length = n →
    haf (fun p q => cruce (f p) (f q)) l = wick ((l.map fun p => forma (f p)).prod) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl
    cases l with
    | nil => rw [hafNada,List.map_nil,List.prod_nil,wick_uno]
    | cons p l =>
      have hw : (l.map fun p => forma (f p)).prod =
          lista (fun i : Fin l.length => f (l.get i)) univ :=
        (Fin.prod_univ_fun_getElem l (fun p => forma (f p))).symm
      rw [hafAbre,List.map_cons,List.prod_cons,hw,abrePuerto]
      refine sum_congr rfl fun i _ => congrArg _ ?_
      rw [ih (l.eraseIdx i).length (by
        have := List.length_eraseIdx_le l i
        simp only [List.length_cons] at hl
        omega) _ rfl]
      refine congrArg wick (mul_left_cancel₀ (formaNoNula (f (l.get i))) ?_)
      rw [quitaUno (fun p => forma (f p)) l i,hw]
      exact (mul_prod_erase univ (fun i : Fin l.length => forma (f (l.get i))) (mem_univ i)).symm

section Valor
variable (amp pend : Lin → ℝ)

def dato (x y : Lin) : ℝ := amp x * amp y * cruce (pend x) (pend y)
def linT (x : Lin) : PolVW := escP (amp x) * forma (pend x)

/-- Los puertos de nudo pasan a formas; los otros no se usan. -/
def formas : MvPolynomial Pto Tau →+* Formal :=
  eval₂Hom (PowerSeries.map escP) (fun p => PowerSeries.C PolVW (linT amp pend p.2))

def deNudo : Set Pto := {p | p.1 = .nudo ∨ p.1 = .libre}

theorem hafNudos (l : List Pto) (hl : ∀ p ∈ l, p ∈ deNudo) :
    haf (qT cte tau (dato amp pend)) l = cte (wick ((l.map fun p => linT amp pend p.2).prod)) := by
  have h1 := hafCambia cte (1 : Pto → Tau) (fun p q : Pto => dato amp pend p.2 q.2)
    (qT cte tau (dato amp pend)) _ l rfl (fun p hp q hq => by
      obtain ⟨a,x⟩ := p
      obtain ⟨b,y⟩ := q
      have ha := hl _ hp
      have hb := hl _ hq
      have hz : (if x = y then idT tau a b else 0) = 0 ∧ signoT (R:=Tau) a = 1 ∧ signoT (R:=Tau) b = 1 ∧
          gradoT tau a = 1 ∧ gradoT tau b = 1 := by
        rcases ha with ha|ha <;> rcases hb with hb|hb <;> cases ha <;> cases hb <;>
          exact ⟨ite_self _,rfl,rfl,rfl,rfl⟩
      obtain ⟨h1,h2,h3,h4,h5⟩ := hz
      change _ = 1 * 1 * ((if x = y then idT tau a b else 0) +
        signoT a * signoT b * (gradoT tau a * gradoT tau b) * cte (dato amp pend x y))
      rw [h1,h2,h3,h4,h5]
      ring)
  have h2 := hafCambia (RingHom.id ℝ) (fun p : Pto => amp p.2) (fun p q : Pto => dato amp pend p.2 q.2)
    (fun p q => cruce (pend p.2) (pend q.2)) _ l rfl (fun _ _ _ _ => rfl)
  rw [hafFormas (fun p : Pto => pend p.2) _ l rfl] at h2
  have e : (l.map (1 : Pto → Tau)).prod = 1 := List.prod_eq_one fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    rfl
  rw [e,one_mul] at h1
  rw [← h1]
  refine congrArg cte (h2.trans ?_)
  rw [← wickEsc]
  refine congrArg wick ?_
  rw [map_list_prod,List.map_map,← List.prod_map_mul]
  rfl

theorem valorFormas (G : MvPolynomial Pto Tau) (hG : G ∈ supported Tau deNudo) (n : ℕ) :
    PowerSeries.coeff ℝ n (gaussL (qT cte tau (dato amp pend)) G) =
      leeW n (formas amp pend G) := by
  have hs (m : Pto →₀ ℕ) (hm : m ∈ G.support) : ∀ p ∈ m.support, p ∈ deNudo := fun p hp =>
    (mem_supported.mp hG) (mem_coe.mpr ((mem_vars p).mpr ⟨m,hm,hp⟩))
  have hw (S : Finset (Pto →₀ ℕ)) (f : (Pto →₀ ℕ) → Formal) :
      leeW n (∑ m ∈ S, f m) = ∑ m ∈ S, leeW n (f m) := by
    unfold leeW
    rw [map_sum]
    exact map_sum wickLineal _ S
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum,map_sum,map_sum,hw]
  refine sum_congr rfl fun m hm => ?_
  set c := MvPolynomial.coeff m G
  have hl : ∀ p ∈ (Finsupp.toMultiset m).toList, p ∈ deNudo := fun p hp =>
    hs m hm p ((Finsupp.mem_toMultiset m p).mp (Multiset.mem_toList.mp hp))
  rw [gaussMonomio,hafNudos amp pend _ hl,productoLista,mul_comm,PowerSeries.coeff_C_mul,leeW,formas,
    coe_eval₂Hom,eval₂_monomial]
  have e : (m.prod fun p k => PowerSeries.C PolVW (linT amp pend p.2) ^ k) =
      PowerSeries.C PolVW (m.prod fun p k => linT amp pend p.2 ^ k) := by
    rw [map_finsuppProd]
    simp only [map_pow]
  rw [e,PowerSeries.coeff_mul_C,PowerSeries.coeff_map,wickEsc,mul_comm]

end Valor
end
end FilasR6.Gau
