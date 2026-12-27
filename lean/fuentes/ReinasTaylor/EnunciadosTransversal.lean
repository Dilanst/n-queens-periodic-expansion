import ReinasTaylor.EnunciadosIntegral
import ReinasTaylor.EnunciadosAplicacion

namespace ReinasTaylor
open Set Finset ReinasExistencia ReinasAnaliticas
noncomputable section

structure Cortes where
  k : ℕ
  c : ℕ → ℝ → ℝ

def Cubre (K : Cortes) (l r : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc l r, K.c 0 x = u x ∧ K.c K.k x = v x ∧
    ∀ i < K.k, K.c i x ≤ K.c (i+1) x

def ancho (K : Cortes) (i : ℕ) (x : ℝ) : ℝ := K.c (i+1) x - K.c i x

def tramo (K : Cortes) (g : Peso) (i : ℕ) (x t : ℝ) : ℝ :=
  ancho K i x * g x (K.c i x + ancho K i x * t)

/-- La hipótesis de regularidad se pide después de sumar los tramos. -/
def transporta (K : Cortes) (g : Peso) (x t : ℝ) : ℝ :=
  ∑ i ∈ range K.k, tramo K g i x t

def LeyAnchos : Prop :=
  ∀ {K : Cortes} {l r : ℝ} {u v : ℝ → ℝ}, Cubre K l r u v →
    ∀ x ∈ Icc l r, (∑ i ∈ range K.k, ancho K i x) = v x - u x

def LeyColapso : Prop :=
  ∀ {K : Cortes} {g : Peso} {i : ℕ} {x t : ℝ},
    K.c (i+1) x = K.c i x → tramo K g i x t = 0

def MargenFisico (a b : ℝ) (p : ℕ) (B S δ : ℝ) (f I : ℝ → ℝ) (s t σ : ℝ)
    (u v : ℝ → ℝ) (g : Peso) : Prop :=
  |s| ≤ S ∧ ∃ l r : ℝ, ∃ K : Cortes, Cubre K l r u v ∧
    Banda l r p B (transporta K g) ∧ Integra l r (transporta K g) I ∧
    (∀ x ∈ Icc l r, ∀ z ∈ Icc (0:ℝ) 1, δ ≤ transporta K g x z + σ) ∧
    (∀ x ∈ Icc l r, f x = (I x + σ)⁻¹) ∧
    (∀ y ∈ Icc a b, s*y+t ∈ Icc l r)

def LeyMargenFisico : Prop :=
  ∀ {a b : ℝ} {p : ℕ} {B S δ : ℝ} {f I : ℝ → ℝ} {s t σ : ℝ}
    {u v : ℝ → ℝ} {g : Peso}, 0 < δ → MargenFisico a b p B S δ f I s t σ u v g →
      Margen a b p B S δ⁻¹ f I s t σ

/-- Las medidas oblicuas usan dy, con la holgura +1 en su denominador. -/
structure Sistema (p : ℕ) (a b B S δ : ℝ) (P I : Perfil) (L : Seccion) : Prop where
  intervalo : a ≤ b
  cota : 0 ≤ B
  escala : 1 ≤ S
  positivo : 0 < δ
  fila : MargenFisico a b p B S δ P.fila I.fila L.sx L.tx 0
    (fun _ => 0) (fun _ => 1) (fun x y => P.columna y * P.resta (x-y) * P.suma (x+y))
  columna : MargenFisico a b p B S δ P.columna I.columna L.sy L.ty 0
    (fun _ => 0) (fun _ => 1) (fun y x => P.fila x * P.resta (x-y) * P.suma (x+y))
  resta : MargenFisico a b p B S δ P.resta I.resta (L.sx-L.sy) (L.tx-L.ty) 1
    (fun d => max 0 (-d)) (fun d => min 1 (1-d))
    (fun d y => P.fila (d+y) * P.columna y * P.suma (d+2*y))
  suma : MargenFisico a b p B S δ P.suma I.suma (L.sx+L.sy) (L.tx+L.ty) 1
    (fun q => max 0 (q-1)) (fun q => min 1 q)
    (fun q y => P.fila (q-y) * P.columna y * P.resta (q-2*y))

def LeySistema : Prop :=
  ∀ {p : ℕ} {a b B S δ : ℝ} {P I : Perfil} {L : Seccion},
    Sistema p a b B S δ P I L → Margenes p a b B S δ⁻¹ P I L

def LeyCotaSistema : Prop :=
  ∀ (g : Malla) {p : ℕ} {B S δ : ℝ} {P I : Perfil} {L : Seccion},
    Sistema p g.iz g.de B S δ P I L → 1 ≤ p →
    ∀ (activo : Bool) (e : ℝ), ∃ A,
      (∀ s : ℕ, Periodo (A s) g.D.toNat) ∧
      ∃ w, PesosEuler p w ∧ ∀ n : ℕ, 0 < n →
        |g.suma (cruce P L activo e) n - sumaMalla A p n| ≤
          (g.de-g.iz+2)*carga p w*(precio p (costeInv (B+1) δ⁻¹ p) S + |e|)/(n:ℝ)^(p+1)

def LeyExpansionSistema : Prop :=
  ∀ (g : Malla) (P : Perfil) (L : Seccion),
    (∀ p, ∃ B S δ I, Sistema p g.iz g.de B S δ P I L) →
    Expansion g (densidad P L) ∧ ∀ (activo : Bool) (e : ℝ), Expansion g (cruce P L activo e)

end
end ReinasTaylor
