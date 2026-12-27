import ReinasEstabilidad.ComparacionMeta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

def Normal (F : Perfil) : Prop := ∀ t ∈ Set.Icc (0:ℝ) 1, F.fila t = F.columna t

def LeyComparacionFisica : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 128 ≤ n → ∀ {x : Tabla n}, Exacta x → x.r = x.c →
     Ajuste n (tablaPerfil x) F (C/(n:ℝ)^2) ∧
     ∀ i j, |p x i j - peso F i j| ≤ C/(n:ℝ)^2

def LeyCasoFisico : Prop :=
  ∃ (F : Perfil) (X : ∀ n : ℕ, Tabla n) (C : ℝ), Fisico F ∧ Normal F ∧ 0 ≤ C ∧
    ∀ n : ℕ, 128 ≤ n → Exacta (X n) ∧ (X n).r = (X n).c ∧
      Ajuste n (tablaPerfil (X n)) F (C/(n:ℝ)^2) ∧
      ∀ i j, |p (X n) i j - peso F i j| ≤ C/(n:ℝ)^2

def LeyBandaExacta : Prop := ∀ {n : ℕ} {x : Tabla n}, Exacta x → Banda x bajo alto
def LeyErrorCero : Prop := ∀ {n : ℕ} {x : Tabla n}, Exacta x → ErrorTabla x 0

end
end ReinasEstabilidad
