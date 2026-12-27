import ReinasNewton.CriterioMeta
import ReinasNewton.HojasMeta
import ReinasNewton.RedFijaMeta
import ReinasNewton.UniformeMeta
import ReinasNewton.FuenteMeta
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

open ReinasOperador

def lecturaArbol {l d : ℕ} (a : Injerto Fin l) (b : Clase d)
    (g : ∀ n, Fin n → Fin n → ℝ) :=
  conHojas a (fun _ => univ) 1 (fun _ i => marcaClase b i.val) g

def TodasLasHojas (F : Perfil) (X : ∀ n, Tabla n) (Y : Caminos) : Prop :=
  ∀ {l d : ℕ} (a : Injerto Fin l) (b : Clase d),
    let U := lecturaArbol a b (fun n => p (X n))
    let V := fun k => lecturaArbol a b (fun n => aprox (Y n) k)
    let W := fun r => lecturaArbol a b (fun n => pesoFijo (Y n) r)
    let c := coefClases (fun _ : Unit => b)
    Minimo (c 1) d ∧
    (∀ n ≥ 128, U n = 1/(d:ℝ) + bordeClase b n / n) ∧
    (Corte (V 1) c 3 ∧ Rama F 3 (V 1)) ∧
    ∀ q : ℕ, Corte U c q ∧ Rama F q U ∧
      (Corte (V (Nat.log 2 q)) c q ∧ Rama F q (V (Nat.log 2 q))) ∧
      (Corte (W (q/2)) c q ∧ Rama F q (W (q/2)))

def LeyAlcance : Prop :=
  ∃ (F : Perfil) (X : ∀ n, Tabla n) (Y : Caminos), Fisico F ∧ Normal F ∧
    valida F Y ∧ (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c) ∧
    TableroD F Y ∧ CortesClases F X Y ∧ TodasLasHojas F X Y

end
end ReinasNewton
