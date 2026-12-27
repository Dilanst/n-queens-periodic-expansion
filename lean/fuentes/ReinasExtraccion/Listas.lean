import ReinasRecorte
namespace ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasOperador
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Una lista conserva la multiplicidad aunque se repitan letra y fase. -/
abbrev Termino := List ℕ × ℂ
def cargaPal (t : List Termino) : Palabras :=
  ⟨range t.length, fun i => (t.getD i ([],0)).1, fun i => (t.getD i ([],0)).2⟩

def lee {E : Type} [AddCommMonoid E] (f : Termino → E) (t : List Termino) : E :=
  (t.map f).sum

def bloque (n : ℕ) (w : ℕ → List Termino) := (List.range n).flatMap w

theorem leeRango {E : Type} [AddCommMonoid E] (f : Termino → E) (t : List Termino) :
    (∑ i ∈ range t.length, f (t.getD i ([],0))) = lee f t := by
  induction t with
  | nil => simp [lee]
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_zero,List.getD_cons_succ,ih]
    simp [lee,add_comm]

theorem leeConcat {E : Type} [AddCommMonoid E] (f : Termino → E) (t u : List Termino) :
    lee f (t ++ u) = lee f t + lee f u := by simp [lee]

theorem leeBloque {E : Type} [AddCommMonoid E] (f : Termino → E)
    (n : ℕ) (w : ℕ → List Termino) :
    lee f (bloque n w) = ∑ i ∈ range n, lee f (w i) := by
  induction n with
  | zero => simp [lee,bloque]
  | succ n ih =>
    have h : bloque (n+1) w = bloque n w ++ w n := by simp [bloque,List.range_succ]
    rw [h,leeConcat,ih,sum_range_succ]

def enFondo (s : ℕ) (e : Termino) := asignacion s e.1 • e.2

theorem leeTorres (s : ℕ) (t : List Termino) :
    valorTorres (cargaPal t) s = lee (enFondo s) t := leeRango (enFondo s) t

def junta (z : ℂ) (e f : Termino) : Termino := (e.1 ++ f.1, z * e.2 * f.2)

def tensor (z : ℂ) (t u : List Termino) : List Termino :=
  t.flatMap fun e => u.map (junta z e)

theorem leeTensor {E : Type} [AddCommMonoid E] (f : Termino → E)
    (z : ℂ) (t u : List Termino) :
    lee f (tensor z t u) = lee (fun e => lee (fun e' => f (junta z e e')) u) t := by
  induction t with
  | nil => simp [lee,tensor]
  | cons a l ih =>
    change lee f (u.map (junta z a) ++ tensor z l u) = _
    rw [leeConcat,ih]
    simp [lee,Function.comp_def]

theorem leeFactor {E : Type} [CommSemiring E] (f : Termino → E) (t : List Termino) (a : E) :
    lee (fun i => a * f i) t = a * lee f t := by
  induction t with
  | nil => simp [lee]
  | cons i t ih =>
    unfold lee at *
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,mul_add]

theorem separaTensor {E : Type} [CommSemiring E] (f g h : Termino → E)
    (z : ℂ) (w : E) (t u : List Termino)
    (he : ∀ e ∈ t, ∀ e' ∈ u, f (junta z e e') = w * h e' * g e) :
    lee f (tensor z t u) = w * lee g t * lee h u := by
  rw [leeTensor]
  have H : t.map (fun e => lee (fun e' => f (junta z e e')) u) =
      t.map (fun e => (w*lee h u) * g e) := by
    apply List.map_congr_left
    intro e hem
    have H' : u.map (fun e' => f (junta z e e')) = u.map (fun e' => (w*g e)*h e') := by
      apply List.map_congr_left
      intro e' he'
      rw [he e hem e' he']
      ring
    change (u.map _).sum = _
    rw [H']
    change lee (fun e' => w*g e*h e') u = _
    rw [leeFactor]
    ring
  change (t.map _).sum = _
  rw [H]
  change lee (fun e => w*lee h u*g e) t = _
  rw [leeFactor]
  ring

theorem tensorTorres (s : ℕ) (z : ℂ) (t u : List Termino) :
    lee (enFondo s) (tensor z t u) = z * lee (enFondo s) t * lee (enFondo s) u := by
  apply separaTensor
  intro e _ f _
  simp only [enFondo, junta, asignacion, List.map_append, List.prod_append, Complex.real_smul,
    Complex.ofReal_mul]
  ring

def letra (b : ℕ → ℕ → ℂ) (k : ℕ) : List Termino :=
  bloque (k+1) fun h => [([h],b k h)]

theorem valorLetra (s k : ℕ) (b : ℕ → ℕ → ℂ) :
    lee (enFondo s) (letra b k) =
    ∑ h ∈ range (k+1), (fondo s h / fondo s 0) • b k h := by
  rw [letra,leeBloque]
  simp [lee,enFondo,asignacion]

def razon (a i : ℕ) : ℂ := - ((i:ℂ)+1) / ((a:ℂ)+1)

/-- El índice exterior a es el grado menos uno. -/
def palabrasLog (b : ℕ → ℕ → ℂ) (a : ℕ) : List Termino :=
  letra b (a+1) ++ bloque a (fun i =>
    if _h : i < a then tensor (razon a i) (palabrasLog b i) (letra b (a-i)) else [])
termination_by a

theorem pasoPalabras (b : ℕ → ℕ → ℂ) (s a : ℕ) :
    lee (enFondo s) (palabrasLog b a) = lee (enFondo s) (letra b (a+1)) +
    ∑ i ∈ range a, razon a i * lee (enFondo s) (palabrasLog b i) *
      lee (enFondo s) (letra b (a-i)) := by
  rw [palabrasLog,leeConcat,leeBloque]
  congr 1
  exact sum_congr rfl fun i hi => by rw [dif_pos (mem_range.mp hi),tensorTorres]

end
end ReinasExtraccion
