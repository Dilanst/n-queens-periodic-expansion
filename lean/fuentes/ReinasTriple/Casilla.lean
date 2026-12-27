import ReinasTriple.Juegos

/-! Sumas en el mismo exterior. Se conservan todos los pares ordenados,
incluidos los dos índices iguales al quitar el producto desconectado. -/
namespace ReinasTriple.Red
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior ReinasRefina ReinasFibras.Insercion
open ReinasRamas ReinasSaldo
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2800

variable {s : ℕ} {U : Atomos} {L R C : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ} {g : Atomos → ℂ → ℂ}

def V (X : Atomos) (a : Finset ℕ) := X.filter (fun e => ¬ Disjoint e a)
def D (X : Atomos) (a : Finset ℕ) := X.filter (fun e => Disjoint e a)
def E (a e : Finset ℕ) : ℂ := (((a ∩ e).card - 1 : ℕ):ℂ)

def S (X : Atomos) (u : Finset ℕ → ℂ) (a : Finset ℕ) :=
  ∑ e ∈ X, E a e * u e

def F (X : Atomos) (u : Finset ℕ → ℂ) (T : Atomos) :=
  ∑ e ∈ X, E (Libre.ocupadas T) e * u e

variable (X : Atomos) (u v : Finset ℕ → ℂ)

theorem individual (a : Finset ℕ) : F X u {a} = S X u a := by
  simp [F,S,Libre.ocupadas]

theorem doble {a b : Finset ℕ} (h : Disjoint b a) (e : Finset ℕ) :
    E (Libre.ocupadas {b,a}) e = E a e + E b e +
      (if ¬ Disjoint e a ∧ ¬ Disjoint e b then 1 else 0) := by
  have hu : Libre.ocupadas {b,a} ∩ e = (a ∩ e) ∪ (b ∩ e) := by
    ext i
    simp [Libre.ocupadas]
    tauto
  have hd : Disjoint (a ∩ e) (b ∩ e) :=
    h.symm.mono inter_subset_left inter_subset_left
  have test (a : Finset ℕ) : ¬ Disjoint e a ↔ 0 < (a ∩ e).card := by
    rw [disjoint_comm,Finset.not_disjoint_iff,card_pos]
    simp [Finset.Nonempty]
  have heq (p q : ℕ) :
      p+q-1 = p-1 + (q-1) + (if 0 < p ∧ 0 < q then 1 else 0) := by
    split <;> omega
  unfold E
  rw [hu,card_union_of_disjoint hd,heq]
  simp only [test,Nat.cast_add]
  split <;> simp

theorem dos {a b : Finset ℕ} (h : Disjoint b a) :
    F X u {b,a} = S X u a + S X u b + ∑ e ∈ V X a ∩ V X b, u e := by
  have he : V X a ∩ V X b =
      X.filter (fun e => ¬Disjoint e a ∧ ¬Disjoint e b) := by
    ext i
    simp only [V,mem_inter,mem_filter]
    tauto
  rw [he,sum_filter,F,S,S,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [doble h,add_mul,add_mul,ite_mul,one_mul,zero_mul]

theorem vecinos (H : FondoAxial U L R C s)
    (hne : ∀ a ∈ fibrasFila U L, a.Nonempty) {a : Finset ℕ} (ha : a ∈ fibrasFila U L) :
    vetos U L {a} = V (fibrasFila U L) a := by
  ext e
  rw [V,mem_filter]
  by_cases he : e ∈ fibrasFila U L
  · rw [vetoEsChoque H (uno H ha) he,and_iff_right he]
    simp only [mem_singleton,exists_eq_left]
    apply or_iff_right_of_imp
    rintro rfl
    obtain ⟨i,hi⟩ := hne _ he
    exact Finset.not_disjoint_iff.mpr ⟨i,hi,hi⟩
  exact iff_of_false (fun h => he (mem_sdiff.mp h).1) (fun h => he h.1)

theorem libres (H : FondoAxial U L R C s)
    (hne : ∀ a ∈ fibrasFila U L, a.Nonempty) {a : Finset ℕ} (ha : a ∈ fibrasFila U L) :
    disponibles U L {a} = D (fibrasFila U L) a := by
  have he := vecinos H hne ha
  unfold vetos V at he
  ext b
  have hh := Finset.ext_iff.mp he b
  have hb : b ∈ disponibles U L {a} → b ∈ fibrasFila U L := fun h => (mem_filter.mp h).1
  rw [mem_sdiff,mem_filter] at hh
  rw [D,mem_filter]
  by_cases h : b ∈ fibrasFila U L
  · simp only [h,true_and] at hh ⊢
    exact not_iff_not.mp hh
  exact iff_of_false (fun h' => h (hb h')) (fun h' => h h'.1)

theorem cruza : (∑ a ∈ X, u a * S X v a) = ∑ a ∈ X, v a * S X u a := by
  simp only [S,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold E
  rw [inter_comm j i]
  ring

theorem parte (a : Finset ℕ) : ∑ b ∈ D X a, u b =
    (∑ b ∈ X, u b) - ∑ b ∈ V X a, u b := by
  exact eq_sub_of_add_eq (sum_filter_add_sum_filter_not X (fun b => Disjoint b a) u)

theorem simetria :
    (∑ a ∈ X, u a * ∑ b ∈ D X a, u b * S X u b) =
    ∑ a ∈ X, u a * S X u a * ∑ b ∈ D X a, u b := by
  simp only [D,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [show Disjoint i j ↔ Disjoint j i from disjoint_comm]
  split <;> ring

theorem coincide :
    (∑ a ∈ X, u a * ∑ b ∈ D X a, u b * ∑ e ∈ V X a ∩ V X b, u e) =
    ∑ e ∈ X, u e * ∑ a ∈ V X e, u a * ∑ b ∈ V X e \ V X a, u b := by
  have hi (a b : Finset ℕ) :
      V X a ∩ V X b = X.filter (fun e => ¬Disjoint e a ∧ ¬Disjoint e b) := by
    ext i
    simp only [V,mem_inter,mem_filter]
    tauto
  have hs (e a : Finset ℕ) :
      V X e \ V X a = X.filter (fun b => ¬Disjoint b e ∧ Disjoint b a) := by
    ext i
    simp only [V,mem_sdiff,mem_filter]
    tauto
  simp_rw [hi,hs]
  have mueve (p : Prop) [Decidable p] (f : Finset ℕ → ℂ) :
      (if p then ∑ i ∈ X, f i else 0) = ∑ i ∈ X, if p then f i else 0 := by
    by_cases h : p <;> simp [h]
  simp only [D,V,sum_filter,mul_sum,mul_ite,mul_zero,mueve]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [show Disjoint e a ↔ Disjoint a e from disjoint_comm,
    show Disjoint e b ↔ Disjoint b e from disjoint_comm]
  by_cases hx : Disjoint a e <;> by_cases hy : Disjoint b e <;>
    by_cases hz : Disjoint b a <;> simp [hx,hy,hz] <;> ring

def traza :=
  ∑ e ∈ X, u e * ∑ a ∈ V X e, u a * ∑ b ∈ V X e ∩ V X a, u b

def fisico :=
  ∑ i ∈ X, (3*v i*S X u i + (3/2)*u i*S X u i^2 -
    u i/2 * ∑ j ∈ V X i, u j * ∑ k ∈ V X i ∩ V X j, u k)

theorem balance (h : ∀ a ∈ X, S X u a = -(∑ b ∈ V X a, u b)) :
    (∑ a ∈ X, (2*v a*S X u a + 4*u a*S X v a +
      u a * ∑ b ∈ D X a, u b * F X u {b,a})) -
      2*(∑ a ∈ X, u a*S X u a)*(∑ b ∈ X, u b) = 2*fisico X u v := by
  have hd (a) :
      u a * (∑ b ∈ D X a, u b * F X u {b,a}) =
        u a * S X u a * (∑ b ∈ D X a, u b) +
        u a * (∑ b ∈ D X a, u b * S X u b) +
        u a * (∑ b ∈ D X a, u b * ∑ e ∈ V X a ∩ V X b, u e) := by
    rw [mul_assoc,← mul_add,← mul_add]
    congr 1
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    rw [dos X u (mem_filter.mp hb).2,← mul_sum]
    ring
  have hh := ReinasSaldo.Fila.triangulo X (V X) u v (S X u) h
  unfold fisico
  rw [← hh]
  simp_rw [hd]
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [simetria,coincide]
  have hl : (∑ a ∈ X, 4*u a*S X v a) = 4*(∑ a ∈ X, v a * S X u a) := by
    rw [← cruza X u v,mul_sum]
    exact sum_congr rfl fun a _ => mul_assoc _ _ _
  rw [hl]
  have hp : (∑ a ∈ X, u a*S X u a * ∑ b ∈ D X a, u b) =
      (∑ a ∈ X, u a*S X u a) * (∑ b ∈ X, u b) -
      (∑ a ∈ X, u a*S X u a * ∑ b ∈ V X a, u b) := by
    simp_rw [parte,mul_sub]
    rw [sum_sub_distrib,← sum_mul]
  rw [hp]
  simp_rw [show ∀ a, 2*v a*S X u a = 2*(v a*S X u a) from fun _ => mul_assoc _ _ _,
    show ∀ a, 3*v a*S X u a = 3*(v a*S X u a) from fun _ => mul_assoc _ _ _,
    show ∀ a, u a/2 = (1/2)*u a from fun _ => by ring]
  simp only [mul_assoc (1/2:ℂ),← mul_sum]
  ring

end
end ReinasTriple.Red

namespace ReinasTriple.Fisico
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior ReinasRefina ReinasFibras.Insercion
open ReinasRamas ReinasSaldo
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2800

variable {s : ℕ} {U : Atomos} {L R C : Finset ℕ}
  {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ} {g : Atomos → ℂ → ℂ}

open Red
def fuenteR (X : Atomos) (x : Finset ℕ → ℂ → ℂ) (T : Atomos) (z : ℂ) :=
  F X (dx x z) T

def v (x : Finset ℕ → ℂ → ℂ) (a : Finset ℕ) := jet (x a) 2

theorem regular (W : Camino U L R x P) :
    Juegos.Regular U L (fuenteR (fibrasFila U L) x) := by
  intro T _
  unfold fuenteR F
  apply Finset.analyticAt_sum
  intro e he
  exact analyticAt_const.mul (W.pesos e he).deriv

theorem primera (W : Camino U L R x P) (a : Finset ℕ) :
    deriv (fuenteR (fibrasFila U L) x {a}) 0 = 2 * S (fibrasFila U L) (v x) a := by
  have ef : fuenteR (fibrasFila U L) x {a} = fun z =>
      ∑ e ∈ fibrasFila U L, E a e * deriv (x e) z := by
    funext z
    exact individual _ (dx x z) _
  rw [ef]
  have h := HasDerivAt.sum (u:=fibrasFila U L) (x:=(0:ℂ)) (fun e he =>
    ((W.pesos e he).deriv.differentiableAt.hasDerivAt.const_mul (E a e)))
  rw [h.deriv,S,mul_sum]
  refine sum_congr rfl fun e he => ?_
  have he' : deriv (deriv (x e)) 0 = 2 * v x e := by
    simpa [v,jetSig _ 0,jetCero,dslope_same,one_add_one_eq_two] using jetDeriv (W.pesos e he) 1
  rw [he']
  ring

theorem vacia (X : Atomos) (x : Finset ℕ → ℂ → ℂ) :
    fuenteR X x ∅ = fun _ => 0 := by
  funext z
  simp [fuenteR,F,E,Libre.ocupadas]

theorem d1 (H : FondoAxial U L R C s) (W : Camino U L R x P) :
    jet (Libre.particion U L x) 1 = ∑ e ∈ fibrasFila U L, dx x 0 e := by
  have hg : Juegos.Regular U L (fun _ _ => 1) := fun _ _ => analyticAt_const
  have h : Juegos.suma U L x (fun _ _ => 1) = Libre.particion U L x := by
    funext z
    simp [Juegos.suma,Libre.particion]
  simpa [h] using Juegos.primero H W hg

theorem n1 (H : FondoAxial U L R C s) (W : Camino U L R x P) :
    jet (Libre.numerador U L x) 1 =
      ∑ e ∈ fibrasFila U L, dx x 0 e * S (fibrasFila U L) (dx x 0) e := by
  change jet (Juegos.suma U L x (fuenteR (fibrasFila U L) x)) 1 = _
  rw [Juegos.primero H W (regular W),vacia]
  simp [fuenteR,individual]

theorem conjunta (H : FondoAxial U L R C s) (W : Camino U L R x P)
    (hne : ∀ a ∈ fibrasFila U L, a.Nonempty)
    (hm : ∀ i ∈ L, Pares.proyecta U L (dx x 0) i = 0) :
    jet (Libre.numerador U L x) 2 -
      jet (Libre.numerador U L x) 1 * jet (Libre.particion U L x) 1 =
        Red.fisico (fibrasFila U L) (dx x 0) (v x) := by
  let X := fibrasFila U L
  let u := dx x 0
  have hs (a) (ha : a ∈ X) : S X u a = -(∑ b ∈ V X a, u b) := by
    have h := Libre.exceso H (uno H ha) hne hm
    rw [vecinos H hne ha] at h
    simpa [S,E,X,u,Libre.ocupadas] using h.symm
  have hj := Juegos.segundo H W (regular W) (vacia _ _)
  rw [d1 H W,n1 H W]
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [mul_sub,← balance X u (v x) hs]
  refine congrArg₂ (fun p q : ℂ => p-q) ?_ (mul_assoc _ _ _).symm
  refine hj.trans ?_
  refine sum_congr rfl fun a ha => ?_
  rw [primera W,libres H hne ha]
  simp only [fuenteR,individual,v,u,X]
  ring

variable {n J p : ℕ} {b B K r : ℝ} {A : Finset ℕ} {w : Finset ℕ → ℂ → ℂ}
  (Y : DatosRama n s J p b B K r A L R C w)
open ReinasMarca ReinasUnica.Bloques ReinasTrayecto ReinasMascara ReinasPaso ReinasEstabilidad ReinasExistencia
def objetivo := Red.fisico (fibrasFila (catalogo n A) L)
  (dx (viva L Y.x) 0) (v (viva L Y.x))

theorem tres :
    LocalU (Balance.motor Y) (fondoW (Balance.pares Y)) 2 0 ↔
    ((2*r:ℝ):ℂ)^3 * objetivo Y = 3 * lee (serieU (Balance.motor Y) 3) 3 0 := by
  have h := conjunta Y.H (caminoDeRama Y)
    (fun e he => noVacioCatalogo n A e (mem_filter.mp he).1)
    (fun _ hi => Margenes.derivada Y hi)
  rw [ReinasSaldo.Fila.triple]
  simp only [h,objetivo,iff_self]

end
end ReinasTriple.Fisico


/-! Clasificación sobre la misma casilla. La sustracción que anula los
tres contactos lineales no presupone que las etiquetas sean distintas. -/
namespace ReinasTriple.Casilla
open Finset ReinasInserta ReinasExtraccion ReinasCorrespondencia ReinasFisica
open ReinasTrayecto ReinasMascara ReinasPaso ReinasEstabilidad ReinasExistencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 2600

variable {n : ℕ} {D L a b e : Finset ℕ} {p q : Fin n × Fin n}

def torre (p : Fin n × Fin n) : Finset ℕ := {p.1.val,n+p.2.val}
def reina (p : Fin n × Fin n) := cuatro p.1 p.2
def en (a : Finset ℕ) (p : Fin n × Fin n) : Prop := a = torre p ∨ a = reina p

theorem tope (p : Fin n × Fin n) : torre p ⊆ reina p := by
  intro i hi
  simp only [torre,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl <;> simp [reina,cuatro]

theorem dos (p : Fin n × Fin n) : (torre p).card = 2 := by
  have h : p.1.val ≠ n+p.2.val := by omega
  simp [torre,h]

theorem fija (ha : a ∈ fibrasFila (catalogo n D) L) (h : 2 ≤ a.card) :
    ∃ p : Fin n × Fin n, en a p := by
  rcases Peso.clasifica ha with ⟨i,j,rfl⟩|hs|⟨i,hi,j,hj,rfl⟩
  · exact ⟨(i,j),.inr rfl⟩
  · omega
  · have hi' := (enFilas.mp hi).2
    obtain ⟨_,hj',hj''⟩ := enColumnas.mp hj
    refine ⟨(⟨i,hi'⟩,⟨j-n,by omega⟩),.inl ?_⟩
    simp [torre,Nat.add_sub_of_le hj']

theorem entre (h : en a p) : torre p ⊆ a ∧ a ⊆ reina p := by
  rcases h with rfl|rfl <;> exact ⟨by first | exact Subset.rfl | exact tope p,
    by first | exact Subset.rfl | exact tope p⟩

theorem fuerza (ha : en a p) (hb : en b q) (h : 2 ≤ (a ∩ b).card) : p = q := by
  by_contra hn
  have hq := encuentro p.1 p.2 q.1 q.2 hn
  have hm : (a ∩ b).card ≤ (reina p ∩ reina q).card := card_le_card
    (subset_inter (inter_subset_left.trans (entre ha).2) (inter_subset_right.trans (entre hb).2))
  unfold reina at hm
  omega

theorem comun (ha : a ∈ fibrasFila (catalogo n D) L)
    (hb : b ∈ fibrasFila (catalogo n D) L) (h : 2 ≤ (a ∩ b).card) :
    ∃ p : Fin n × Fin n, en a p ∧ en b p := by
  obtain ⟨p,hp⟩ := fija ha (h.trans (card_le_card inter_subset_left))
  obtain ⟨q,hq⟩ := fija hb (h.trans (card_le_card inter_subset_right))
  exact ⟨p,hp,(fuerza hp hq h).symm ▸ hq⟩

theorem trans (ha : a ∈ fibrasFila (catalogo n D) L)
    (hb : b ∈ fibrasFila (catalogo n D) L) (he : e ∈ fibrasFila (catalogo n D) L)
    (h : 2 ≤ (a ∩ b).card) (h' : 2 ≤ (b ∩ e).card) : 2 ≤ (a ∩ b ∩ e).card := by
  obtain ⟨p,hp,hb'⟩ := comun ha hb h
  obtain ⟨q,hq,he'⟩ := comun hb he h'
  have heq := fuerza hb' hq (by rw [inter_self]; exact h.trans (card_le_card inter_subset_right))
  subst q
  exact (dos p).symm.le.trans (card_le_card (subset_inter
    (subset_inter (entre hp).1 (entre hb').1) (entre he').1))

def exceso (x : ℕ) : ℂ := ((x-1:ℕ):ℂ)
def uno (x : ℕ) : ℂ := if x = 0 then 0 else 1
def termino (x y z t : ℕ) :=
  exceso x * exceso y + exceso y * exceso z + exceso z * exceso x +
    (x:ℂ)*y*z - uno x * uno y * uno z - (exceso x + exceso y + exceso z)*t

def localiza (a b e : Finset ℕ) :=
  termino (a ∩ b).card (b ∩ e).card (e ∩ a).card (a ∩ b ∩ e).card

theorem gira (a b e : Finset ℕ) : localiza a b e = localiza b e a := by
  have ht : a ∩ b ∩ e = b ∩ e ∩ a := by ext; simp; tauto
  unfold localiza termino
  rw [ht]
  ring

theorem sola {x y z t : ℕ} (hy : y ≤ 1) (hz : z ≤ 1)
    (hm : t = min y z) : termino x y z t = 0 := by
  have hx : (x:ℂ) = exceso x + uno x := by
    cases x with
    | zero => simp [exceso,uno]
    | succ k => simp [exceso,uno]
  rw [hm]
  interval_cases y <;> interval_cases z <;>
    norm_num [termino,min_def,show exceso 0 = 0 by simp [exceso],show exceso 1 = 0 from by simp [exceso],
      show uno 0 = 0 by simp [uno],show uno 1 = 1 by simp [uno]] <;> linear_combination hx

theorem anula (ha : a ∈ fibrasFila (catalogo n D) L)
    (hb : b ∈ fibrasFila (catalogo n D) L) (he : e ∈ fibrasFila (catalogo n D) L)
    (ht : (a ∩ b ∩ e).card ≤ 1) (h : 2 ≤ (a ∩ b).card) : localiza a b e = 0 := by
  obtain ⟨p,hp,hq⟩ := comun ha hb h
  have hy : (b ∩ e).card ≤ 1 := Nat.le_of_not_gt fun hc => by
    have := trans ha hb he h hc
    omega
  have hz : (e ∩ a).card ≤ 1 := by
    by_contra! hc
    have hh := trans he ha hb hc h
    rw [show e ∩ a ∩ b = a ∩ b ∩ e by ext; simp; tauto] at hh
    omega
  apply sola hy hz
  have hh : a ⊆ b ∨ b ⊆ a := by
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
      first | exact .inl Subset.rfl | exact .inl (tope p) | exact .inr (tope p)
  rcases hh with h|h
  · have hs : e ∩ a ⊆ b ∩ e := by
      intro i hi
      exact mem_inter.mpr ⟨h (mem_inter.mp hi).2,(mem_inter.mp hi).1⟩
    rw [inter_eq_left.mpr h,inter_comm a e,min_eq_right (card_le_card hs)]
  · have hs : b ∩ e ⊆ e ∩ a := by
      intro i hi
      exact mem_inter.mpr ⟨(mem_inter.mp hi).2,h (mem_inter.mp hi).1⟩
    rw [inter_eq_right.mpr h,min_eq_left (card_le_card hs)]

theorem fuera (ha : a ∈ fibrasFila (catalogo n D) L)
    (hb : b ∈ fibrasFila (catalogo n D) L) (he : e ∈ fibrasFila (catalogo n D) L)
    (ht : (a ∩ b ∩ e).card ≤ 1) : localiza a b e = 0 := by
  by_cases h : 2 ≤ (a ∩ b).card
  · exact anula ha hb he ht h
  by_cases h' : 2 ≤ (b ∩ e).card
  · rw [gira]
    apply anula hb he ha _ h'
    rwa [show b ∩ e ∩ a = a ∩ b ∩ e by ext; simp; tauto]
  by_cases h'' : 2 ≤ (e ∩ a).card
  · rw [← gira e a b]
    apply anula he ha hb _ h''
    rwa [show e ∩ a ∩ b = a ∩ b ∩ e by ext; simp; tauto]
  have hx : (a ∩ b).card ≤ 1 := by omega
  have hy : (b ∩ e).card ≤ 1 := by omega
  have hz : (e ∩ a).card ≤ 1 := by omega
  have hn (x : ℕ) (h : x ≤ 1) : exceso x = 0 ∧ uno x = x := by
    interval_cases x <;> simp [exceso,uno]
  simp [localiza,termino,(hn _ hx).1,(hn _ hy).1,(hn _ hz).1,
    (hn _ hx).2,(hn _ hy).2,(hn _ hz).2]

theorem pesos (p : Fin n × Fin n) :
    localiza (torre p) (torre p) (torre p) = 4 ∧
    localiza (torre p) (torre p) (reina p) = 4 ∧
    localiza (torre p) (reina p) (reina p) = 12 ∧
    localiza (reina p) (reina p) (reina p) = 54 := by
  have hr : (reina p).card = 4 := cardCuatro _ _
  norm_num [localiza,termino,inter_eq_left.mpr (tope p),inter_eq_right.mpr (tope p),
    dos,hr,exceso,uno]

end
end ReinasTriple.Casilla

namespace ReinasTriple.Suma
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasFibras.Insercion ReinasSaldo ReinasRamas Casilla
open scoped Classical
noncomputable section
set_option maxHeartbeats 5300000
set_option maxRecDepth 3000

abbrev A := Finset ℕ
def pr (a b : A) : ℂ := ((a ∩ b).card:ℂ)
def ind (a b : A) : ℂ := Casilla.uno (a ∩ b).card
def gira (f : A → A → A → ℂ) (a b e : A) := f b e a
def ruta (a b e : A) := Red.E a b * Red.E b e
def comun (a b e : A) := Red.E a b * ((a ∩ b ∩ e).card:ℂ)
def ciclo (k : A → A → ℂ) (a b e : A) := k a b * k b e * k e a
def ancha (X : Finset A) (u : A → ℂ) := ∑ a ∈ X, ∑ b ∈ X, ∑ e ∈ X,
    (pr a b*u a) * (pr b e*u b) * (pr e a*u e)
def total (X : Finset A) (u : A → ℂ) (f : A → A → A → ℂ) :=
  ∑ a ∈ X, ∑ b ∈ X, ∑ e ∈ X, u a * u b * u e * f a b e

variable (X : Finset A) (u v : A → ℂ) (f : A → A → A → ℂ)

theorem vuelta : total X u (gira f) = total X u f := by
  unfold total gira
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => ?_
  ring

theorem roto :
    total X u (fun a b e => f a b e + gira f a b e + gira (gira f) a b e) =
      3 * total X u f := by
  simp only [total,mul_add,sum_add_distrib]
  change total X u f + total X u (gira f) + total X u (gira (gira f)) = _
  rw [vuelta X u (gira f),vuelta X u f]
  change _ = 3 * total X u f
  ring

theorem base (a b e : A) : localiza a b e =
    (ruta a b e + gira ruta a b e + gira (gira ruta) a b e) + ciclo pr a b e -
    ciclo ind a b e - (comun a b e + gira comun a b e + gira (gira comun) a b e) := by
  have hb : b ∩ e ∩ a = a ∩ b ∩ e := by ext; simp; tauto
  have he : e ∩ a ∩ b = a ∩ b ∩ e := by ext; simp; tauto
  simp only [localiza,termino,ciclo,gira,ruta,comun,pr,ind,Red.E,exceso]
  rw [hb,he]
  ring

theorem ancho : total X u (ciclo pr) = ancha X u := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ => ?_
  unfold ciclo
  ring

theorem contacto (a b : A) : ind a b = if ¬Disjoint a b then 1 else 0 := by
  unfold ind Casilla.uno
  simp [Finset.disjoint_iff_inter_eq_empty]

theorem angosto : total X u (ciclo ind) = Red.traza X u := by
  have hi (a b) :
      Red.V X a ∩ Red.V X b = X.filter (fun e => ¬Disjoint e a ∧ ¬Disjoint e b) := by
    ext; simp [Red.V]; tauto
  unfold Red.traza
  simp_rw [hi]
  unfold Red.V
  rw [total]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_filter]
  simp only [show Disjoint b a ↔ Disjoint a b from disjoint_comm]
  by_cases h : Disjoint a b
  · simp [ciclo,contacto,h]
  rw [if_pos h,mul_sum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [ciclo,contacto,if_pos h]
  simp only [show Disjoint e b ↔ Disjoint b e from disjoint_comm]
  by_cases he : Disjoint e a <;> by_cases hb : Disjoint b e <;> simp [he,hb] <;> ring

theorem cuadrado : total X u ruta = ∑ b ∈ X, u b * (Red.S X u b)^2 := by
  rw [total,sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sq,Red.S,← mul_assoc,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc (u b) (∑ e ∈ X, Red.E b e * u e),mul_comm (∑ e ∈ X, Red.E b e * u e),← mul_assoc,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  unfold ruta Red.E
  rw [inter_comm a b]
  ring

theorem anula {U : Atomos} {L : A} (hm : ∀ i ∈ L, Pares.proyecta U L u i = 0) :
    total (fibrasFila U L) u comun = 0 := by
  refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
  have h := Libre.lineas (a ∩ b) (inter_subset_left.trans (mem_filter.mp ha).2) hm
  calc
    _ = (u a * u b * Red.E a b) *
        (∑ e ∈ fibrasFila U L, (((a ∩ b) ∩ e).card:ℂ) * u e) := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      unfold comun
      ring
    _ = 0 := by rw [h,mul_zero]

def mezclada (X : Finset A) (u v : A → ℂ) :=
  ∑ a ∈ X, ∑ e ∈ X, Red.E a e * v a * u e

theorem evalua :
    2 * Red.fisico X u v = 6 * mezclada X u v +
      3 * (∑ a ∈ X, u a * (Red.S X u a)^2) - Red.traza X u := by
  unfold Red.fisico mezclada Red.traza
  conv_lhs => rw [mul_sum]
  conv_rhs =>
    lhs
    lhs
    rw [mul_sum]
  conv_rhs =>
    lhs
    rhs
    rw [mul_sum]
  rw [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h : (∑ e ∈ X, Red.E a e * v a * u e) = v a * Red.S X u a := by
    rw [Red.S,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    ring
  rw [h]
  ring

theorem localizaFisica {U : Atomos} {L : A} (hm : ∀ i ∈ L, Pares.proyecta U L u i = 0) :
    let I := fibrasFila U L
    2 * Red.fisico I u v - 6 * mezclada I u v + ancha I u = total I u localiza := by
  intro I
  have hp : total I u localiza =
      3 * total I u ruta + total I u (ciclo pr) - total I u (ciclo ind) -
        3 * total I u comun := by
    rw [← roto,← roto I u comun]
    simp only [total,base,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [hp,evalua,cuadrado,ancho,angosto,show total I u comun = 0 from anula u hm]
  ring

end
end ReinasTriple.Suma

namespace ReinasTriple.Sitio
open Finset ReinasInserta ReinasExtraccion ReinasCorrespondencia ReinasMascara Casilla
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2400
variable {n : ℕ} {D L a b e : Finset ℕ} (I : Finset (Finset ℕ))
    (u : Finset ℕ → ℂ)

def recorta (p : Fin n × Fin n) (a : Finset ℕ) := if en a p then u a else 0
def peso (I : Finset (Finset ℕ)) (u : Finset ℕ → ℂ) (a : Finset ℕ) :=
  if a ∈ I then u a else 0

theorem sumando (p : Fin n × Fin n) (f : Finset ℕ → ℂ) :
    (∑ a ∈ I, recorta u p a * f a) =
      peso I u (torre p) * f (torre p) + peso I u (reina p) * f (reina p) := by
  have hn : torre p ≠ reina p := by
    intro hh
    have h := dos p
    rw [hh,show (reina p).card = 4 from cardCuatro _ _] at h
    contradiction
  have hm (a : Finset ℕ) :
      recorta u p a * f a = (if a = torre p then u a*f a else 0) +
        (if a = reina p then u a*f a else 0) := by
    by_cases h : a = torre p
    · simp [h,recorta,en,hn]
    simp [h,recorta,en,ite_mul]
  simp_rw [hm]
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  simp [peso,ite_mul]

def pol (t w : ℂ) := 4*t^3 + 12*t^2*w + 36*t*w^2 + 54*w^3

theorem valor (p : Fin n × Fin n) :
    Suma.total I (recorta u p) localiza = pol (peso I u (torre p)) (peso I u (reina p)) := by
  have hw : Suma.total I (recorta u p) localiza =
      ∑ a ∈ I, recorta u p a * ∑ b ∈ I, recorta u p b * ∑ e ∈ I, recorta u p e * localiza a b e := by
    simp only [Suma.total,mul_sum,mul_assoc]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := pesos p
  have h₄ := (gira (reina p) (torre p) (torre p)).trans h₁
  have h₅ := (gira (torre p) (reina p) (torre p)).trans h₄
  have h₆ := (gira (reina p) (torre p) (reina p)).trans h₂
  have h₇ := (gira (reina p) (reina p) (torre p)).trans h₆
  rw [hw]
  simp only [sumando I u p,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,pol]
  ring

theorem una (ha : a ∈ fibrasFila (catalogo n D) L)
    (hb : b ∈ fibrasFila (catalogo n D) L) (he : e ∈ fibrasFila (catalogo n D) L) :
    u a * u b * u e * localiza a b e =
    ∑ p : Fin n × Fin n, recorta u p a * recorta u p b * recorta u p e * localiza a b e := by
  by_cases h : (a ∩ b ∩ e).card ≤ 1
  · simp [fuera ha hb he h]
  have ht : 2 ≤ (a ∩ b ∩ e).card := by omega
  have h₁ : 2 ≤ (a ∩ b).card := ht.trans (card_le_card inter_subset_left)
  obtain ⟨p,hp,hq⟩ := comun ha hb h₁
  obtain ⟨q,he'⟩ := fija he (ht.trans (card_le_card inter_subset_right))
  have hap : 2 ≤ (a ∩ e).card := ht.trans (card_le_card
    (subset_inter (inter_subset_left.trans inter_subset_left) inter_subset_right))
  have heq := fuerza hp he' hap
  subst q
  rw [sum_eq_single_of_mem p (mem_univ _)]
  · simp [recorta,hp,hq,he']
  intro q _ hn
  have hh : ¬en a q := fun hq' => hn (fuerza hq' hq h₁)
  simp [recorta,hh]

def fisica (n : ℕ) (I : Finset (Finset ℕ)) (u : Finset ℕ → ℂ) :=
  ∑ p : Fin n × Fin n, pol (peso I u (torre p)) (peso I u (reina p))

theorem total :
    Suma.total (fibrasFila (catalogo n D) L) u localiza =
    fisica n (fibrasFila (catalogo n D) L) u := by
  unfold fisica
  simp_rw [← valor]
  unfold Suma.total
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun e he => una u ha hb he

end
end ReinasTriple.Sitio
