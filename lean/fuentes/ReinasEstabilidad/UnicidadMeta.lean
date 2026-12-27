import ReinasEstabilidad.FisicaMeta

namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Filter Set
noncomputable section

/-- La convergencia en todos los nodos y casillas es simultánea, para
todos los tamaños suficientemente grandes y toda tabla exacta normalizada. -/
def LeyConvergenciaNodal : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 128 ≤ n ∧
      ∀ {x : Tabla n}, Exacta x → x.r = x.c →
        Ajuste n (tablaPerfil x) F ε ∧ ∀ i j, |p x i j - peso F i j| ≤ ε

/-- La igualdad se refiere a los dominios cerrados de las ecuaciones físicas.
Las extensiones fuera de estos intervalos son libres. -/
def Coinciden (F G : Perfil) : Prop :=
  EqOn F.fila G.fila (Icc (0:ℝ) 1) ∧ EqOn F.columna G.columna (Icc (0:ℝ) 1) ∧
  EqOn F.resta G.resta (Icc (-1:ℝ) 1) ∧ EqOn F.suma G.suma (Icc (0:ℝ) 2)

def LeyUnicidadFisica : Prop :=
  ∀ {F G : Perfil}, Fisico F → Normal F → Fisico G → Normal G → Coinciden F G

end
end ReinasEstabilidad
