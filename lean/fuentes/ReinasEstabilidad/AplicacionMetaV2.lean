import ReinasEnergia.Casillas
import ReinasEstabilidad.FisicaMeta

namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasOperador ReinasTaylor ReinasGanancia ReinasL2
noncomputable section

def ConclusionExacta (N : Nucleo Linea Espacio) (T C a e : ℝ)
    {n : ℕ} (hn : 0 < n) (x : Tabla n) (v : Fin n → Fin n → ℝ) (k : ℕ) : Prop :=
  Conclusion (muestraInv (lineaFis (hn:=hn)) N.J) (mallaPesos hn (p x))
    (mallaPesos hn v) (1/(n:ℝ)) T C a e k

/-- La comparación con el perfil queda incorporada para toda tabla exacta
normalizada. Solo se solicita la precisión de la aproximación v. -/
def PorCasillas (F : Perfil) (N : Nucleo Linea Espacio) (T C a : ℝ) : Prop :=
  ∀ e : ℝ, 0 ≤ e → ∃ n₀ : ℕ, 128 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ hn : 0 < n,
    ∀ x : Tabla n, Exacta x → x.r = x.c →
    ∀ (v : Fin n → Fin n → ℝ) (k : ℕ),
      (∀ i j, |p x i j - v i j| ≤ e*(1/(n:ℝ))^(k+1)) →
      (k = 0 → v = peso F) → ConclusionExacta N T C a e hn x v k

/-- La muestra del perfil por sí sola cubre los dos primeros órdenes. -/
def PorPerfil (F : Perfil) (N : Nucleo Linea Espacio) (T C a : ℝ) : Prop :=
  ∃ n₀ : ℕ, 128 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ hn : 0 < n,
    ∀ x : Tabla n, Exacta x → x.r = x.c →
    ∀ k : ℕ, k ≤ 1 → ConclusionExacta N T C a a hn x (peso F) k

/-- Se amplía la banda de los aproximantes para incluir la tabla exacta.
El máximo también cubre el orden cero con el perfil físico. -/
def costeMargen (a L U B : ℝ) :=
  max a (4 * max alto U * tasa (min bajo L) (max alto U) * B)

/-- Para cada banda y constante B, el umbral sirve para todos los órdenes
y todas las tablas. En grado cero se usa siempre la muestra del perfil. -/
def PorMargenes (F : Perfil) (N : Nucleo Linea Espacio) (T C a : ℝ) : Prop :=
  ∀ L U B : ℝ, 0 < L → 0 < U → 0 ≤ B →
    ∃ n₀ : ℕ, 128 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ hn : 0 < n,
      ∀ x : Tabla n, Exacta x → x.r = x.c →
      ∀ (k : ℕ) (y : Tabla n),
        (0 < k → y.r = y.c ∧ Banda y L U ∧ ErrorTabla y (B*(1/(n:ℝ))^(k+1))) →
        ConclusionExacta N T C a (costeMargen a L U B) hn x
          (if k = 0 then peso F else p y) k

/-- Un mismo núcleo continuo admite las tres aplicaciones a la inversa
de la tabla exacta. Existen tablas normalizadas únicas en todos los tamaños
a partir de 128. -/
def LeyAplicacion : Prop :=
  (∀ n : ℕ, 128 ≤ n → ∃! x : Tabla n, Exacta x ∧ x.r = x.c) ∧
  ∀ {F : Perfil} (hp : Fisico F), Normal F → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∃ (N : Nucleo Linea Espacio) (M : ℝ), N.H = Hfis F ∧ N.c = columnas F ∧
      N.q = innerₗ Espacio ∧ N.K = (operador hp).toLinearMap ∧ ControlH F M ∧
      let T := costeHilbert δ M (3*M)
      let C := costeHJ M T
      ∃ a : ℝ, 0 ≤ a ∧
        PorCasillas F N T C a ∧ PorPerfil F N T C a ∧ PorMargenes F N T C a

end
end ReinasEstabilidad
