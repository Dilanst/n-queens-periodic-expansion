import ReinasEstabilidad.IteraMeta
import ReinasEstabilidad.Levanta
import ReinasEstabilidad.AplicacionMetaV2
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

open ReinasOperador ReinasL2

def muestraLog (F : Perfil) (n : ℕ) : Tabla n :=
  ⟨fun i => Real.log (F.fila (medio i)),fun i => Real.log (F.columna (medio i)),
    fun k => Real.log (F.resta (nd n k)),fun k => Real.log (F.suma (na n k))⟩

def Trayecto (F : Perfil) (n : ℕ) (Y : ℕ → Indice n → ℝ) : Prop :=
  Y 0 = levanta (muestraLog F n) ∧
  Itera (espacioNewton n) (masas n) (blancoNewton n) Y

def aprox (Y : ℕ → Indice n → ℝ) (k : ℕ) (i j : Fin n) :=
  Real.exp (Y k (.inl (i,j)))

def LeyTrayecto : Prop :=
  ∀ F : Perfil, ∀ n : ℕ, 0 < n → ∃! Y, Trayecto F n Y

def LeyTasaNewton : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F → ∀ k : ℕ,
   ∃ (E : ℝ) (N : ℕ), 0 < E ∧ 128 ≤ N ∧
    ∀ n ≥ N, ∀ Y, Trayecto F n Y →
    ∀ x : Tabla n, Exacta x → x.r = x.c →
      (∀ i, |Y k i - levanta x i| ≤ E/(n:ℝ)^(k+2)) ∧
      ∀ i j, |p x i j - aprox Y k i j| ≤ E*(1/(n:ℝ))^(k+2)

def PorNewton (F : Perfil) (N : Nucleo Linea Espacio) (T C a : ℝ) : Prop :=
  ∀ k : ℕ, ∃ (e : ℝ) (n₀ : ℕ), 0 < e ∧ 128 ≤ n₀ ∧
    ∀ n ≥ n₀, ∀ hn : 0 < n, ∀ Y, Trayecto F n Y →
    ∀ x : Tabla n, Exacta x → x.r = x.c →
      ConclusionExacta N T C a e hn x (aprox Y k) (k+1)

def LeyInversaNewton : Prop :=
  ∀ {F : Perfil} (hp : Fisico F), Normal F → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∃ (N : Nucleo Linea Espacio) (M : ℝ), N.H = Hfis F ∧ N.c = columnas F ∧
      N.q = innerₗ Espacio ∧ N.K = (operador hp).toLinearMap ∧ ControlH F M ∧
      let T := costeHilbert δ M (3*M)
      let C := costeHJ M T
      ∃ a : ℝ, 0 ≤ a ∧ PorPerfil F N T C a ∧ PorNewton F N T C a

end
end ReinasEstabilidad
