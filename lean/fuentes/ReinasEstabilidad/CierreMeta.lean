import ReinasEstabilidad.RedNewtonCortaMeta
import ReinasEstabilidad.RadioMeta
import ReinasEstabilidad.TorresMeta
import ReinasEstabilidad.PeriodosMeta
import ReinasEstabilidad.UnicidadMeta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

open ReinasOperador ReinasExistencia ReinasAnaliticas

/-- Una expresión puede darse directamente, como suma, o mediante una red
en la que basta probar la expansión de los aproximantes de Newton. -/
inductive EntradaNewton (F : Perfil) (X : ∀ n, Tabla n) (Y : ∀ n, ℕ → Indice n → ℝ) :
    ℕ → (ℕ → ℝ) → Prop where
  | directa {q f} (h : ReinasOperador.Rama F q f) : EntradaNewton F X Y q f
  | suma {q} (s : Finset ℕ) (f : ℕ → ℕ → ℝ)
      (h : ∀ i ∈ s, EntradaNewton F X Y q (f i)) :
      EntradaNewton F X Y q (fun n => ∑ i ∈ s, f i n)
  | tabla {q k : ℕ} {ι : ℕ → Type} {β : Type} (S : ∀ n, Finset (ι n)) (s : Finset β)
      (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n)
      {d M : ℕ} {L A : ℝ} (hq : q ≤ 2^k) (hL : 0 ≤ L) (hA : 0 ≤ A)
      (ht : ∀ n ≥ M, 0 < n → ((S n).card:ℝ) ≤ L*(n:ℝ)^d)
      (hw : ∀ n ≥ M, 0 < n → ∀ i ∈ S n, |w n i| ≤ A)
      (h : ReinasOperador.Rama F q
        (normalizada S d (red s w (leeCasillas e (fun n => aprox (Y n) k))))) :
      EntradaNewton F X Y q (normalizada S d (red s w (leeCasillas e (fun n => p (X n)))))

def LeyEntrada : Prop :=
  ∀ {F : Perfil} {X : ∀ n, Tabla n} {Y : ∀ n, ℕ → Indice n → ℝ},
    Fisico F → Normal F →
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) →
    ∀ {q f}, EntradaNewton F X Y q f → ReinasOperador.Rama F q f

/-- Antes de cualquier hipótesis del motor se fijan un perfil único,
las tablas y las iteraciones correspondientes a todos los tamaños. -/
def LeyEntrega : Prop :=
  ∃ (F : Perfil) (X : ∀ n : ℕ, Tabla n) (Y : ∀ n, ℕ → Indice n → ℝ) (C : ℝ),
    Fisico F ∧ Normal F ∧ 0 ≤ C ∧
    (∀ G, Fisico G → Normal G → Coinciden F G) ∧
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n) ∧
      Ajuste n (tablaPerfil (X n)) F (C/(n:ℝ)^2) ∧
      ∀ i j, |p (X n) i j - peso F i j| ≤ C/(n:ℝ)^2) ∧
    (∃ N ≥ 128, ∀ k : ℕ, ∃ E : ℝ, 0 < E ∧ ∀ n ≥ N, ∀ i j,
      |p (X n) i j - aprox (Y n) k i j| ≤ E*(1/(n:ℝ))^((2^k : ℕ)+1)) ∧
    ∀ (D : OrdenMotor) (P det M₂ : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J L b : CampoRaiz) (t : ℕ → ℝ),
      PaquetesDeFila D → RaizInicial D P det B T → TorresHomogeneas T t → RestoTorres T →
      DatosArranque det M₂ B T J L → RadioUniforme J → RadioUniforme L → RadioUniforme b →
      (∀ j : ℕ, 1 ≤ j → ∀ q, EntradaNewton F X Y q (junta (estacionarios J L b) B j)) →
      let R := residuoLog Q (logPredictor P det J L b)
      (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ TrianguloZ R (junta (estacionarios J L b) B) ∧
      ∀ d τ : ℕ → ℝ,
        (∀ j, 1 ≤ j → j ≤ 2 → Plano (estacionarios J L b j) (d (j-1))) →
        (∀ j, 1 ≤ j → j ≤ 2 → Plano (fun n => (n:ℝ)^j * B j n) (τ (j+1))) →
        (∀ c, SerieZ R c → ∀ z : ℤ, c 1 z = d 0 + τ 2 ∧ c 2 z = d 1 + τ 3) ∧
        ErrorO 3 (fun n => R n - ((d 0 + τ 2) / n + (d 1 + τ 3) / (n:ℝ)^2))

end
end ReinasEstabilidad
