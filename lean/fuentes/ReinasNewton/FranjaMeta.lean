import ReinasNewton.LineasMeta
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

structure CorteD where
  a : ℕ
  d : ℕ
  menor : a < d

def CorteD.x (b : CorteD) := (b.a:ℝ)/b.d
def CorteD.L (b : CorteD) : Seccion := ⟨1,b.x,1,0⟩
def CorteD.malla (b : CorteD) : Malla :=
  ⟨0,2*((b.d:ℤ)-b.a),2*b.d,b.d,by have := b.menor; omega,by have := b.menor; omega⟩
def CorteD.salto (b : CorteD) (n : ℕ) := b.a*(n/b.d)

def CorteD.lado (b : CorteD) (n : ℕ) : Prop := 0 < n ∧ b.d ∣ n ∧ b.salto n < n
def CorteD.et (b : CorteD) (h : b.lado n) : Fin (2*n) :=
  ⟨n+b.salto n,by have := h.2.2; omega⟩

def vista (k : Fin (2*n)) (v : Indice n → ℝ) : ℝ :=
  (∑ i, ∑ j, if idD i j = k then v (.inl (i,j)) else 0)/(n:ℝ) + v (.inr (.inl k))

def toma (b : CorteD) (f : ∀ n, Indice n → ℝ) (n : ℕ) : ℝ :=
  if h : b.lado n then vista (b.et h) (f n) else 0

abbrev Caminos := ∀ n, ℕ → Indice n → ℝ
def valida (F : Perfil) (Y : Caminos) : Prop := ∀ n : ℕ, 0 < n → Trayecto F n (Y n)

def respuesta (b : CorteD) (Y : Caminos) : ℕ → ℝ :=
  toma b (fun n i => Real.exp (Y n 0 i) * (Y n 1 i - Y n 0 i))

def cambio (b : CorteD) (Y : Caminos) (k : ℕ) : ℕ → ℝ :=
  toma b (fun n i => Real.exp (Y n k i) - Real.exp (Y n 0 i))

def sumaD (F : Perfil) (b : CorteD) := b.malla.suma (ReinasTaylor.densidad F b.L)

def defectoD (F : Perfil) (b : CorteD) (n : ℕ) :=
  if b.d ∣ n then 1 - F.resta b.x - sumaD F b n else 0

def recortaD (b : CorteD) (t : ℝ) (a : ℕ → ℕ → ℝ) (j n : ℕ) : ℝ :=
  if b.d ∣ n then (if j = 0 then t else 0) - a j n else 0

def LeyMallaD : Prop :=
  ∀ (b : CorteD) (F : Perfil) (n : ℕ) (h : b.lado n),
    nd n (b.et h) = b.x ∧
    (∑ i, ∑ j, if idD i j = b.et h then peso F i j else 0)/(n:ℝ) = sumaD F b n

def LeyRespuesta : Prop :=
  ∀ {F : Perfil} {Y : Caminos}, Fisico F → Normal F → valida F Y →
    ∀ b, (∀ n : ℕ, 0 < n → respuesta b Y n = defectoD F b n) ∧
    ∃ a : ℕ → ℕ → ℝ, (∀ q, Corte (sumaD F b) a q) ∧
      let c := recortaD b (1 - F.resta b.x) a
      (∀ q, Corte (respuesta b Y) c q) ∧ (∀ n, c 0 n = 0 ∧ c 1 n = 0)

def LeyCambio : Prop :=
  ∀ {F : Perfil} {Y : Caminos}, Fisico F → Normal F → valida F Y →
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 128 ≤ N ∧
    ∀ (b : CorteD) (k : ℕ) (n : ℕ), N ≤ n →
      cambio b Y (k+1) n - respuesta b Y n ∈
        Set.Icc (0:ℝ) (C/(n:ℝ)^(2*((2^k : ℕ)+1)))

def LeyPeriodicaD : Prop :=
  ∀ {F : Perfil} {Y : Caminos}, Fisico F → Normal F → valida F Y →
    ∀ b, ∃ c : ℕ → ℕ → ℝ, (∀ n, c 0 n = 0 ∧ c 1 n = 0) ∧
      (∀ q, Corte (respuesta b Y) c q) ∧
      ∀ (k q : ℕ), q < 2*((2^k : ℕ)+1) → Corte (cambio b Y (k+1)) c q

end
end ReinasNewton
