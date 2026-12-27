import ReinasOperador.EnunciadosCampo

namespace ReinasOperador
open ReinasGanancia
noncomputable section

inductive LetraCampo where
  | e | g | j

/-- El booleano verdadero indica el signo negativo. Se conservan las
repeticiones de una palabra al desarrollar los productos. -/
abbrev TerminoCampo := Bool × List LetraCampo
abbrev ListaCampo := List TerminoCampo

def juntaCampo (x y : TerminoCampo) : TerminoCampo :=
  (x.1 != y.1, x.2 ++ y.2)
def productoCampo (s t : ListaCampo) : ListaCampo :=
  s.flatMap (fun x => t.map (juntaCampo x))
def cambiaCampo (s : ListaCampo) : ListaCampo := s.map (fun x => (!x.1, x.2))

def bloqueCampo : ListaCampo := [(true,[.g]), (true,[.j]), (true,[.g,.j])]
def listaSerie : ℕ → ListaCampo
  | 0 => []
  | p+1 => bloqueCampo ++ productoCampo bloqueCampo (listaSerie p)

def listaCampo (p : ℕ) : ListaCampo :=
  [(false,[.e]), (true,[.j])] ++ cambiaCampo (listaSerie p) ++
    productoCampo [(true,[.j])] (listaSerie p)

def Longitudes (s : ListaCampo) (d : ℕ) : Prop :=
  ∀ t ∈ s, 1 ≤ t.2.length ∧ t.2.length ≤ d

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (h : ℝ) (E G J : Matrix ι ι ℝ)

def letraMatriz : LetraCampo → Matrix ι ι ℝ
  | .e => E
  | .g => G
  | .j => J

/-- La potencia es el número exacto de índices internos de la palabra. -/
def palabraMatriz (w : List LetraCampo) : Matrix ι ι ℝ :=
  h^(w.length-1) • (w.map (letraMatriz E G J)).prod

def terminoMatriz (t : TerminoCampo) : Matrix ι ι ℝ :=
  if t.1 then -palabraMatriz h E G J t.2 else palabraMatriz h E G J t.2

def sumaCampo (s : ListaCampo) : Matrix ι ι ℝ :=
  (s.map (terminoMatriz h E G J)).sum

end

def LeyLongitudesProducto : Prop :=
  ∀ {s t : ListaCampo} {d e : ℕ}, Longitudes s d → Longitudes t e →
    Longitudes (productoCampo s t) (d+e)

def LeyUnePalabras : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℝ) (E G J : Matrix ι ι ℝ)
    (x y : List LetraCampo), 1 ≤ x.length → 1 ≤ y.length →
    palabraMatriz h E G J (x ++ y) =
      encadena h (palabraMatriz h E G J x) (palabraMatriz h E G J y)

def LeyProductoCampo : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℝ) (E G J : Matrix ι ι ℝ)
    {s t : ListaCampo} {d e : ℕ}, Longitudes s d → Longitudes t e →
    sumaCampo h E G J (productoCampo s t) =
      encadena h (sumaCampo h E G J s) (sumaCampo h E G J t)

def LeyCambiaCampo : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℝ) (E G J : Matrix ι ι ℝ) (s : ListaCampo),
    sumaCampo h E G J (cambiaCampo s) = -sumaCampo h E G J s

def LeyCadenasSerie : Prop :=
  ∀ p : ℕ, Longitudes (listaSerie p) (2*p) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℝ) (E G J : Matrix ι ι ℝ),
    sumaCampo h E G J (listaSerie p) = serie h (-(compone h G J)) p

def LeyCadenasCampo : Prop :=
  ∀ p : ℕ, Longitudes (listaCampo p) (2*p+1) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (h : ℝ) (E G J : Matrix ι ι ℝ),
    campo h E G J p = sumaCampo h E G J (listaCampo p)

def LeyCotaPalabra : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {h B : ℝ} {E G J : Matrix ι ι ℝ},
    0 ≤ h → (Fintype.card ι:ℝ)*h ≤ 6 → 0 ≤ B →
    Entradas E B → Entradas G B → Entradas J B →
    ∀ w : List LetraCampo, 1 ≤ w.length →
      Entradas (palabraMatriz h E G J w) (B*(6*B)^(w.length-1))

end
end ReinasOperador
