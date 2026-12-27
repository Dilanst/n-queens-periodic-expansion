import ReinasGanancia.EnunciadosRed
namespace ReinasGanancia
open ReinasTaylor Set
noncomputable section

def Campo (m p : ℕ) (L R : ℤ) (f : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, (L:ℝ) ≤ a → a ≤ b → b ≤ (R:ℝ) → Limpio m a b → Reg a b p f

def Sobre (a b : ℝ) (u v : ℝ → ℝ) (A : Peso) (L R : ℤ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc (u x) (v x), A x y ∈ Icc (L:ℝ) R

def Tramo (a b : ℝ) (u v : ℝ → ℝ) (F G : Peso) : Prop :=
  ∀ x ∈ Icc a b, Deriva (u x) (v x) (G x) (F x)

def valor (G : Peso) (u v : ℝ → ℝ) (x : ℝ) := G x (v x) - G x (u x)

def LeyPartir : Prop :=
  ∀ {m p : ℕ} {a b : ℝ} {u v f : ℝ → ℝ} {A : Peso} {L R : ℤ}
    {P : (ℝ → ℝ) → (ℝ → ℝ) → Prop},
    0 < m → Limpio (12*m) a b → L < R → Borde m A → Campo m p L R f →
    (∀ c w d, Par m a b c w → Par m a b w d → P c w → P w d → P c d) →
    Par m a b u v → Sobre a b u v A L R →
    (∀ c d, Par m a b c d → Antes a b u c → Antes a b d v → EnCarta a b c d p f A → P c d) →
    P u v

def LeyPartirTres : Prop :=
  ∀ {m p : ℕ} {a b : ℝ} {u v f g h : ℝ → ℝ} {A H T F G : Peso}
    {L R M S N V : ℤ},
    0 < m → a ≤ b → Limpio (12*m) a b → Par m a b u v →
    L < R → Borde m A → Campo m p L R f → Sobre a b u v A L R →
    M < S → Borde m H → Campo m p M S g → Sobre a b u v H M S →
    N < V → Borde m T → Campo m p N V h → Sobre a b u v T N V →
    Tramo a b u v F G →
    (∀ {s t l r} {c d : ℝ → ℝ} {I}, Caja a b c d s t l r →
      EnCarta a b c d p f A → EnCarta a b c d p g H → EnCarta a b c d p h T →
      Suma a b c d F I → Reg a b (p+1) I) →
    Reg a b (p+1) (valor G u v)

structure Nivel (m p : ℕ) (P : Perfil) : Prop where
  fila : Campo m p 0 1 P.fila
  columna : Campo m p 0 1 P.columna
  resta : Campo m p (-1) 1 P.resta
  suma : Campo m p 0 2 P.suma

def Ecuacion (L R : ℤ) (σ : ℝ) (f u v : ℝ → ℝ) (F : Peso) : Prop :=
  ∀ x ∈ Icc (L:ℝ) R, ∃ I, Area (u x) (v x) (F x) I ∧ 0 < I+σ ∧ f x = (I+σ)⁻¹

structure Fisico (P : Perfil) : Prop where
  r : ∃ B, Cero 0 1 B P.fila
  c : ∃ B, Cero 0 1 B P.columna
  d : ∃ B, Cero (-1) 1 B P.resta
  s : ∃ B, Cero 0 2 B P.suma
  fila : Ecuacion 0 1 0 P.fila (fun _ => 0) (fun _ => 1)
    (fun x y => P.columna y * P.resta (x-y) * P.suma (x+y))
  columna : Ecuacion 0 1 0 P.columna (fun _ => 0) (fun _ => 1)
    (fun y x => P.fila x * P.resta (x-y) * P.suma (x+y))
  resta : Ecuacion (-1) 1 1 P.resta (fun d => max 0 (-d)) (fun d => min 1 (1-d))
    (fun d y => P.fila (d+y) * P.columna y * P.suma (d+2*y))
  suma : Ecuacion 0 2 1 P.suma (fun q => max 0 (q-1)) (fun q => min 1 q)
    (fun q y => P.fila (q-y) * P.columna y * P.resta (q-2*y))

def LeyAvance : Prop :=
  ∀ {m p : ℕ} {P : Perfil}, Fisico P → 0 < m → Nivel m p P → Nivel (12*m) (p+1) P

def LeyRegularidad : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ p : ℕ, Nivel (12^p) p P

end
end ReinasGanancia
