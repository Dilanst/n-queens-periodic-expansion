import ReinasMomentos.Equilibrio

namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000

/-- Dos etiquetas independientes de Taylor miran la misma casilla. -/
def casillasDobles (n : ℕ) : Finset (Fin n × Fin n) := univ
def parDoble : Finset Bool := univ
def pesoDoble (_n : ℕ) (_ : Fin _n × Fin _n) : ℝ := 1
def miraDoble (n : ℕ) (z : Fin n × Fin n) (_ : Bool) := z

def masaCuadrada (f : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, (f n i j)^2)/(n:ℝ)^2

def masaInicialDos (Y : Caminos) := masaCuadrada (fun n => aprox (Y n) 0)
def masaFisicaDos (X : ∀ n, Tabla n) := masaCuadrada (fun n => p (X n))

/-- La fuente de comparación en las casillas. Las vacantes no cambian por el
parámetro de comparación, pero sí participan en el operador y la lectura. -/
def fuenteDos (X : ∀ n, Tabla n) (n : ℕ) : Indice n → ℝ :=
  Sum.elim (fun z => -3 * (p (X n) z.1 z.2)^2) (fun _ => 0)

def respuestaDos (X : ∀ n, Tabla n) (n : ℕ) :=
  adjunta (quieta X) n (fuenteDos X n)

def observaDos (Y : Caminos) (v : ∀ n, Indice n → ℝ) (n : ℕ) :=
  (-2/3:ℝ) * parFisico (fuente (inicial Y n)) (v n)

def LeyLecturaCuadrada : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (X : ∀ n, Tabla n) (Y : Caminos) (v : Indice n → ℝ),
    GramFirme (inicial (quieta X) n) (fuenteDos X n) v →
    lecturaReal casillasDobles 2 parDoble pesoDoble miraDoble Y X n =
      (-2/3:ℝ) * parFisico (fuente (inicial Y n)) v

def LeyCorteCuadrado : Prop :=
  ∀ {F : Perfil} {X : ∀ n, Tabla n} {Y : Caminos},
    Fisico F → Normal F →
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) →
    ∀ {v : ∀ n, Indice n → ℝ},
      (∀ n ≥ 128, GramFirme (inicial (quieta X) n) (fuenteDos X n) (v n)) →
      ∀ a b, Corte (masaInicialDos Y) a 3 → Ciclica (b 0) → Ciclica (b 1) →
        (Corte (masaFisicaDos X) (dosTerminos a b) 3 ↔ Corte (observaDos Y v) b 1)

def LeyCuadradoReal : Prop :=
  ∀ {F : Perfil} {X : ∀ n, Tabla n} {Y : Caminos},
    Fisico F → Normal F →
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) →
    ∀ {a b}, Corte (masaInicialDos Y) a 3 → Corte (observaDos Y (respuestaDos X)) b 1 →
      Corte (masaFisicaDos X) (dosTerminos a b) 3

end
end ReinasMomentos
