import ReinasOperador.EnunciadosRed

/-!
# Las redes de casillas de coste uno

Formas de coste uno (§ de las contracciones) sin campos ni marcas: sitios unidos sólo por
identidades, directamente o a través de nudos. Son de cuatro tipos: tres sitios en una
casilla, dos dobles en una misma línea, cuadrados de ejes y rombos.

Cada red está en el formato de la parte del predictor, `normalizada S d (red univ w f)`, con la lectura de casillas
`f n y k = V n (casilla n y k).1 (casilla n y k).2`, que es `leeCasillas casilla V`. Con `V n = p (X n)` y las
masas P = V/n, cada red es n veces el término correspondiente de U₁.

Los índices y = (a, x, b) se leen así: `y.1 = a`, `y.2.1 = x`, `y.2.2 = b`.
-/

namespace ReinasRedes
noncomputable section
open Finset ReinasExistencia ReinasOperador

/-! ## Tres sitios en una casilla: 8 Σ P³ -/

def indicesUna (n : ℕ) : Finset (Fin n × Fin n) := univ

def casillaUna (n : ℕ) (y : Fin n × Fin n) (_ : Fin 3) : Fin n × Fin n := y

def redUna (V : ∀ n, Fin n → Fin n → ℝ) : ℕ → ℝ :=
  normalizada indicesUna 2
    (red univ (fun _ _ => (8:ℝ)) (fun n y k => V n (casillaUna n y k).1 (casillaUna n y k).2))

/-! ## Dos dobles en una misma línea: −9/2 Σ P_e² P_e'²

Familias: 0 filas, 1 columnas, 2 diagonales de diferencia, 3 diagonales de suma. Con y = (i, j, t), la segunda
casilla es (i, t) en la fila, (t, j) en la columna, (t, t + j − i) en la diagonal de diferencia y (t, i + j − t)
en la de suma. -/

def admisible (F : Fin 4) (n : ℕ) (y : Fin n × Fin n × Fin n) : Prop :=
  (F.val = 2 → (y.1 : ℕ) ≤ y.2.2 + y.2.1 ∧ (y.2.2 : ℕ) + y.2.1 < n + y.1) ∧
  (F.val = 3 → (y.2.2 : ℕ) ≤ y.1 + y.2.1 ∧ (y.1 : ℕ) + y.2.1 < n + y.2.2)

instance (F : Fin 4) (n : ℕ) (y : Fin n × Fin n × Fin n) : Decidable (admisible F n y) := by
  unfold admisible; infer_instance

def indicesDoble (F : Fin 4) (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  univ.filter (fun y => admisible F n y)

def segundaDoble (F : Fin 4) (n : ℕ) (y : Fin n × Fin n × Fin n) : Fin n × Fin n :=
  if F.val = 0 then (y.1, y.2.2)
  else if F.val = 1 then (y.2.2, y.2.1)
  else if F.val = 2 then
    (if h : (y.1 : ℕ) ≤ y.2.2 + y.2.1 ∧ (y.2.2 : ℕ) + y.2.1 < n + y.1 then
      (y.2.2, ⟨(y.2.2 : ℕ) + y.2.1 - y.1, by omega⟩) else (y.1, y.2.1))
  else
    (if h : (y.2.2 : ℕ) ≤ y.1 + y.2.1 ∧ (y.1 : ℕ) + y.2.1 < n + y.2.2 then
      (y.2.2, ⟨(y.1 : ℕ) + y.2.1 - y.2.2, by omega⟩) else (y.1, y.2.1))

def casillaDoble (F : Fin 4) (n : ℕ) (y : Fin n × Fin n × Fin n) (k : Fin 4) : Fin n × Fin n :=
  if (k : ℕ) < 2 then (y.1, y.2.1) else segundaDoble F n y

def redDoble (F : Fin 4) (V : ∀ n, Fin n → Fin n → ℝ) : ℕ → ℝ :=
  normalizada (indicesDoble F) 3
    (red univ (fun _ _ => (-9/2:ℝ)) (fun n y k => V n (casillaDoble F n y k).1 (casillaDoble F n y k).2))

/-! ## Cuadrados de ejes: ½ Σ P(a,x) P(a,x+h) P(a+h,x) P(a+h,x+h)

Con y = (a, x, b), h = b − a y la columna opuesta x + b − a. -/

def indicesCuadrado (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  univ.filter (fun y => (y.1 : ℕ) ≤ y.2.1 + y.2.2 ∧ (y.2.1 : ℕ) + y.2.2 < n + y.1)

def columnaOpuesta (n : ℕ) (y : Fin n × Fin n × Fin n) : Fin n :=
  if h : (y.1 : ℕ) ≤ y.2.1 + y.2.2 ∧ (y.2.1 : ℕ) + y.2.2 < n + y.1 then
    ⟨(y.2.1 : ℕ) + y.2.2 - y.1, by omega⟩ else y.2.1

def casillaCuadrado (n : ℕ) (y : Fin n × Fin n × Fin n) (k : Fin 4) : Fin n × Fin n :=
  if (k : ℕ) = 0 then (y.1, y.2.1)
  else if (k : ℕ) = 1 then (y.1, columnaOpuesta n y)
  else if (k : ℕ) = 2 then (y.2.2, y.2.1)
  else (y.2.2, columnaOpuesta n y)

def redCuadrado (V : ∀ n, Fin n → Fin n → ℝ) : ℕ → ℝ :=
  normalizada indicesCuadrado 3
    (red univ (fun _ _ => (1/2:ℝ)) (fun n y k => V n (casillaCuadrado n y k).1 (casillaCuadrado n y k).2))

/-! ## Rombos: ½ Σ P(a,x) P(b,x) P(m,x−s) P(m,x+s)

Con y = (a, x, b), a y b de la misma paridad, m = (a + b)/2 y s = |a − b|/2. Los lados van por las diagonales y
las diagonales del rombo por la columna x y la fila m. -/

def mitad {n : ℕ} (y : Fin n × Fin n × Fin n) : ℕ := ((y.1 : ℕ) + y.2.2) / 2

def semi {n : ℕ} (y : Fin n × Fin n × Fin n) : ℕ := (max (y.1 : ℕ) y.2.2 - min (y.1 : ℕ) y.2.2) / 2

def indicesRombo (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  univ.filter (fun y => (y.1 : ℕ) % 2 = (y.2.2 : ℕ) % 2 ∧ semi y ≤ y.2.1 ∧ (y.2.1 : ℕ) + semi y < n)

def casillaRombo (n : ℕ) (y : Fin n × Fin n × Fin n) (k : Fin 4) : Fin n × Fin n :=
  if h : semi y ≤ y.2.1 ∧ (y.2.1 : ℕ) + semi y < n then
    (if (k : ℕ) = 0 then (y.1, y.2.1)
     else if (k : ℕ) = 1 then (y.2.2, y.2.1)
     else if (k : ℕ) = 2 then (⟨mitad y, by have := y.1.isLt; have := y.2.2.isLt; unfold mitad; omega⟩,
       ⟨(y.2.1 : ℕ) - semi y, by have := y.2.1.isLt; omega⟩)
     else (⟨mitad y, by have := y.1.isLt; have := y.2.2.isLt; unfold mitad; omega⟩,
       ⟨(y.2.1 : ℕ) + semi y, h.2⟩))
  else (y.1, y.2.1)

def redRombo (V : ∀ n, Fin n → Fin n → ℝ) : ℕ → ℝ :=
  normalizada indicesRombo 3
    (red univ (fun _ _ => (1/2:ℝ)) (fun n y k => V n (casillaRombo n y k).1 (casillaRombo n y k).2))

end
end ReinasRedes
