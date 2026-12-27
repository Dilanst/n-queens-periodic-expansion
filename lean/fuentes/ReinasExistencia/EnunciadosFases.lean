import ReinasExistencia.EnunciadosFibras

/-!
# Fase de un extremo afín en una progresión

El extremo es (A n + b) / D. Para la clase r + mℤ se desplaza b a b - D r.
El período D m es suficiente y no se exige que sea mínimo.
-/
namespace ReinasExistencia
open ReinasAnaliticas Finset
noncomputable section

def faseAfin (A b D m n : ℤ) : ℤ := (A*n + b) % (D*m)

def FaseEntera : Prop :=
  ∀ A b D m n : ℤ, faseAfin A b D m (n + D*m) = faseAfin A b D m n

/-- También se admiten múltiplos negativos y traslaciones independientes
de todas las coordenadas restantes. -/
def FaseCoordenadas : Prop :=
  ∀ {ι : Type} (s : Finset ι) (A b D m n t : ℤ) (C x y : ι → ℤ),
    faseAfin A (b + ∑ i ∈ s, C i * (x i + y i * (D*m))) D m (n + t * (D*m)) =
    faseAfin A (b + ∑ i ∈ s, C i * x i) D m n

def EnClase (A b D m r n : ℤ) : Prop :=
  ∃ k : ℤ, ((A*n + b : ℤ) : ℝ) / (D:ℝ) = ((r + m*k : ℤ) : ℝ)

def FiltroExtremo : Prop :=
  ∀ A b D m r n : ℤ, 0 < D → 0 < m →
    (EnClase A b D m r n ↔ faseAfin A (b - D*r) D m n = 0)

/-- El valor en cero se fija por separado para respetar la convención de extremos. -/
def lecturaFase (A b D m : ℤ) (cero : ℝ) (leer : ℤ → ℝ) (n : ℕ) : ℝ :=
  let z := faseAfin A b D m n
  if z = 0 then cero else leer z

def PeriodoLectura : Prop :=
  ∀ (A b D m : ℤ) (cero : ℝ) (leer : ℤ → ℝ), 0 < D → 0 < m →
    Periodo (lecturaFase A b D m cero leer) (D*m).toNat

def LecturaCiclica : Prop :=
  ∀ (A b D m : ℤ) (cero : ℝ) (leer : ℤ → ℝ), 0 < D → 0 < m →
    Ciclica (lecturaFase A b D m cero leer)

open scoped Classical in
def pesoPunto (A b D m r : ℤ) (w : ℝ) (n : ℕ) : ℝ :=
  if EnClase A b D m r n then w else 0

def PuntoCiclico : Prop :=
  ∀ (A b D m r : ℤ) (w : ℝ), 0 < D → 0 < m → Ciclica (pesoPunto A b D m r w)

/-- También cubre la precisión p inferior al primer orden no nulo j. -/
def ArbolMonomio : Prop :=
  ∀ {f : ℕ → ℝ}, Ciclica f → ∀ j p : ℕ, Arbol 1 p (fun n => f n / (n:ℝ)^j)

def ArbolLectura : Prop :=
  ∀ (A b D m : ℤ) (cero : ℝ) (leer : ℤ → ℝ), 0 < D → 0 < m → ∀ j p : ℕ,
    Arbol 1 p (fun n => lecturaFase A b D m cero leer n / (n:ℝ)^j)

def ArbolPunto : Prop :=
  ∀ (A b D m r : ℤ) (w : ℝ), 0 < D → 0 < m → ∀ p : ℕ,
    Arbol 1 p (fun n => pesoPunto A b D m r w n / (n:ℝ))

def ArbolPar : Prop :=
  ∀ p : ℕ, Arbol 1 p (fun n => (if n % 2 = 0 then 1 else 0 : ℝ) / (n:ℝ))

end
end ReinasExistencia
