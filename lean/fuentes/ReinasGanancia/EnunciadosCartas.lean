import ReinasGanancia.EnunciadosTira

/-!
# Cartas de los cuatro márgenes

El intervalo transversal tiene extremos afines u y v en la pieza [a,b].
Cada factor admite su propio intervalo de regularidad en su coordenada
física. Los cuatro integrandos usan la misma medida que en Sistema.
-/
namespace ReinasGanancia
open Set Finset ReinasTaylor

def EnCarta (a b : ℝ) (u v : ℝ → ℝ) (p : ℕ) (f : ℝ → ℝ) (arg : Peso) : Prop :=
  ∃ c d : ℝ, c ≤ d ∧
    (∀ x ∈ Icc a b, ∀ z ∈ Icc (0:ℝ) 1, arg x (u x+(v x-u x)*z) ∈ Icc c d) ∧
    Reg c d p f

def LeyNormalizaCarta : Prop :=
  ∀ {a b : ℝ} {u v : ℝ → ℝ} {p : ℕ} {f : ℝ → ℝ} {arg : Peso},
    EnCarta a b u v p f arg → ∀ m i : ℝ, m ≠ 0 →
    (∀ x y, arg x y = m*(y+i*x)) →
    Tira a b u v i p (fun z => f (m*z))

/-- La escala se absorbe en cada función sin cambiar la variable de integración. -/
def LeyCarta : Prop :=
  ∀ (p : ℕ) {a b l r s t : ℝ} {u v I f g h : ℝ → ℝ} {A H T : Peso},
    Caja a b u v s t l r →
    EnCarta a b u v p f A → EnCarta a b u v p g H → EnCarta a b u v p h T →
    Suma a b u v (fun x y => f (A x y) * g (H x y) * h (T x y)) I →
    ∀ m i n j w k : ℝ, m ≠ 0 → n ≠ 0 → w ≠ 0 →
    (∀ x y, A x y = m*(y+i*x)) → (∀ x y, H x y = n*(y+j*x)) →
    (∀ x y, T x y = w*(y+k*x)) → Reg a b (p+1) I

def LeyCartaFila : Prop :=
  ∀ (p : ℕ) {a b l r s t : ℝ} {u v I : ℝ → ℝ} (P : Perfil), Caja a b u v s t l r →
    EnCarta a b u v p P.columna (fun _ y => y) →
    EnCarta a b u v p P.resta (fun x y => x-y) →
    EnCarta a b u v p P.suma (fun x y => x+y) →
    Suma a b u v (fun x y => P.columna y * P.resta (x-y) * P.suma (x+y)) I →
    Reg a b (p+1) I

def LeyCartaColumna : Prop :=
  ∀ (p : ℕ) {a b l r s t : ℝ} {u v I : ℝ → ℝ} (P : Perfil), Caja a b u v s t l r →
    EnCarta a b u v p P.fila (fun _ x => x) →
    EnCarta a b u v p P.resta (fun y x => x-y) →
    EnCarta a b u v p P.suma (fun y x => x+y) →
    Suma a b u v (fun y x => P.fila x * P.resta (x-y) * P.suma (x+y)) I →
    Reg a b (p+1) I

def LeyCartaResta : Prop :=
  ∀ (p : ℕ) {a b l r s t : ℝ} {u v I : ℝ → ℝ} (P : Perfil), Caja a b u v s t l r →
    EnCarta a b u v p P.fila (fun d y => d+y) →
    EnCarta a b u v p P.columna (fun _ y => y) →
    EnCarta a b u v p P.suma (fun d y => d+2*y) →
    Suma a b u v (fun d y => P.fila (d+y) * P.columna y * P.suma (d+2*y)) I →
    Reg a b (p+1) I

def LeyCartaSuma : Prop :=
  ∀ (p : ℕ) {a b l r s t : ℝ} {u v I : ℝ → ℝ} (P : Perfil), Caja a b u v s t l r →
    EnCarta a b u v p P.fila (fun q y => q-y) →
    EnCarta a b u v p P.columna (fun _ y => y) →
    EnCarta a b u v p P.resta (fun q y => q-2*y) →
    Suma a b u v (fun q y => P.fila (q-y) * P.columna y * P.resta (q-2*y)) I →
    Reg a b (p+1) I

/-- Al reunir tramos transversales solo se pide la identidad en la pieza. -/
def LeySumaCartas : Prop :=
  ∀ {a b : ℝ} {p n : ℕ} {I : ℝ → ℝ} (J : ℕ → ℝ → ℝ),
    (∀ i < n, Reg a b (p+1) (J i)) →
    (∀ x ∈ Icc a b, I x = ∑ i ∈ range n, J i x) →
    Reg a b (p+1) I

end ReinasGanancia
