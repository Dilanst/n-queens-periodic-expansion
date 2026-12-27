import ReinasFormulas.Meta
import ReinasC2Filas

/-! # El fondo sin marca en el coste tres: b₆ − b₂ b₄ + b₂³/3

Se toma una pata a como raíz y se separa la componente conexa que la contiene. Multiplicando por el exceso de
su nudo y sumando en los nudos, cada trozo S queda multiplicado por su coste, y los trozos de coste dos y cuatro
ya se conocen. -/
namespace ReinasTercero.FondoTres
open Finset ReinasMarca ReinasCoste ReinasCoste.Diagrama ReinasConjunto ReinasC2Radios
open ReinasC2Conjunto.Marca
open ReinasC2Filas.Vacio
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {m : ℕ} (x : Lista m)

local notation "ft_p" => ReinasC2Conjunto.Marca.coste

/-- El momento de un trozo de la lista. -/
def ft_w (S : Finset (Fin m)) : ℝ := wick (trozo x S)

/-- Particiones de T en dos trozos, el primero de coste dos. -/
def ft_h (T : Finset (Fin m)) : ℝ := ∑ R ∈ T.powerset, if ft_p x R = 2 then ft_w x R * ft_w x (T \ R) else 0

theorem ft_resta {T R : Finset (Fin m)} (h : R ⊆ T) : ft_p x (T \ R) + ft_p x R = ft_p x T := sum_sdiff h

/-- Coste dos: el trozo entero es conexo. Coste cuatro: se quitan las particiones en dos, contadas una vez. -/
theorem ft_conexa {a : Fin (nP x)} {T : Finset (Fin m)} (ha : nodo x a ∈ T) (ht : ft_p x T = 4) :
    conexaP x a T = ft_w x T - ft_h x T/2 := by
  let k : Finset (Fin m) → ℝ := fun R => if ft_p x R = 2 then ft_w x R * ft_w x (T \ R) else 0
  have h1 : ft_w x T = conexaP x a T + ∑ R ∈ cortes x a T, k R := by
    have hu : T ∈ cortes x a T := (entra x a T T).mpr ⟨Subset.rfl,ha⟩
    have h0 : k T = 0 := if_neg (by omega)
    rw [ft_w,desglosa x a T ha,← add_sum_erase _ _ hu,← add_sum_erase _ k hu,h0,zero_add,sdiff_self,
      show trozo x ⊥ = 1 by change trozo x ∅ = 1; simp [trozo],wick_uno,mul_one]
    refine congrArg (_ + ·) (sum_congr rfl fun S hs => ?_)
    obtain ⟨hne,hs⟩ := mem_erase.mp hs
    simp only [k]
    split
    next h => rw [ft_w,basica x a S ((entra x a _ _).mp hs).2 h]; rfl
    next h =>
      by_contra hv
      have := ReinasC2Filas.Vacio.parte x hs hne hv
      omega
  have h2 : ft_h x T = 2 * ∑ R ∈ cortes x a T, k R := by
    unfold ft_h
    rw [← sum_filter_add_sum_filter_not _ (fun S : Finset (Fin m) => nodo x a ∈ S),two_mul]
    unfold cortes
    refine congrArg (_ + ·) (sum_bij' (fun S _ => T \ S) (fun S _ => T \ S) ?_ ?_ ?_ ?_ ?_)
    · intro S hS
      obtain ⟨h,h'⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,mem_sdiff.mpr ⟨ha,h'⟩⟩
    · intro S hS
      obtain ⟨h,h'⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,fun q => (mem_sdiff.mp q).2 h'⟩
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hS).1)
    · intro S hS
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hS).1)
    intro S hS
    have hs := mem_powerset.mp (mem_filter.mp hS).1
    have h := ft_resta x hs
    have e : ft_p x (T \ S) = 2 ↔ ft_p x S = 2 := by omega
    simp only [k,e,Finset.sdiff_sdiff_eq_self hs,mul_comm]
  linarith

/-- Lo que resta cada trozo S: su parte conexa por el momento del complemento. -/
def ft_G (S : Finset (Fin m)) : ℝ :=
  if ft_p x S = 2 then ft_w x S * ft_w x (univ \ S) else
    if ft_p x S = 4 then (ft_w x S - ft_h x S/2) * ft_w x (univ \ S) else 0

theorem ft_raiz (a : Fin (nP x)) (hg : grado x = 6) :
    wick (ejes x) = conexaP x a univ + ∑ S ∈ cortes x a univ, ft_G x S := by
  have ht : ft_p x univ = 6 := hg
  have hu : univ ∈ cortes x a univ := (entra _ _ _ _).mpr ⟨Subset.rfl,mem_univ _⟩
  have h0 : ft_G x univ = 0 := by simp [ft_G,ht]
  change wick (trozo x univ) = _
  rw [desglosa x a univ (mem_univ _),← add_sum_erase _ _ hu,← add_sum_erase _ (ft_G x) hu,h0,zero_add,
    sdiff_self,show trozo x ⊥ = 1 by change trozo x ∅ = 1; simp [trozo],wick_uno,mul_one]
  refine congrArg (_ + ·) (sum_congr rfl fun S hs => ?_)
  obtain ⟨hne,hs⟩ := mem_erase.mp hs
  have hm := ((entra x a _ _).mp hs).2
  unfold ft_G
  split_ifs with h h'
  · rw [ft_w,basica x a S hm h]; rfl
  · rw [ft_conexa x hm h']; rfl
  · by_contra hv
    have p := ReinasC2Filas.Vacio.parte x hs hne hv
    obtain ⟨l,hl⟩ := parW x _ (right_ne_zero_of_mul hv)
    have := ft_resta x (subset_univ S)
    omega

/-- La suma de los diagramas de un perfil de coste tres. -/
theorem ft_local (hx : x ∈ listas m 6) : 6 * ∑ D ∈ bloqueD 3 x, ReinasPuente.Fondo.coef D =
    6 * wick (ejes x) - ∑ S ∈ (univ : Finset (Fin m)).powerset, (ft_p x S:ℝ) * ft_G x S := by
  have hg : grado x = 6 := enLista.mp hx
  choose a ha using sobre x
  have h (i : Fin m) : (exceso (x i):ℝ) * wick (ejes x) =
      exceso (x i) * ∑ D ∈ bloqueD 3 x, ReinasPuente.Fondo.coef D +
      ∑ S ∈ (univ : Finset (Fin m)).powerset, if i ∈ S then (exceso (x i):ℝ) * ft_G x S else 0 := by
    have k := ft_raiz x (a i) hg
    have e : conexaP x (a i) univ = ∑ D ∈ bloqueD 3 x, ReinasPuente.Fondo.coef D := by
      rw [← sumaPareos (g := 3) x hx (a i)]
      simp only [conexaP,zonaTotal]
    rw [k,e,mul_add]
    congr 1
    rw [cortes,sum_filter,ha i,mul_sum]
    exact sum_congr rfl fun S _ => by rw [mul_ite,mul_zero]
  have s := Finset.sum_congr (rfl : (univ : Finset (Fin m)) = univ) fun i _ => h i
  rw [← sum_mul,sum_add_distrib,← sum_mul,sum_comm] at s
  have hs : (∑ i, (exceso (x i):ℝ)) = 6 := by exact_mod_cast hg
  rw [hs] at s
  have t (S : Finset (Fin m)) : (∑ i, if i ∈ S then (exceso (x i):ℝ) * ft_G x S else 0) =
      (ft_p x S:ℝ) * ft_G x S := by
    rw [← sum_filter,← sum_mul]
    congr 1
    unfold ReinasC2Conjunto.Marca.coste
    push_cast
    exact sum_congr (by ext; simp) fun _ _ => rfl
  simp only [t] at s
  linarith

end
end ReinasTercero.FondoTres
