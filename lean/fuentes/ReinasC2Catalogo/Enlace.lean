import ReinasC2Respuesta.RedCuatro

/-! Contracción de cada dirección del catálogo antes de extraer el grado auxiliar. -/
namespace ReinasC2Catalogo.Enlace
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso.Ensamble (Perfil indice matrizRama polSitios Vivas Admitida izq der
  Coinciden nudosEn pesoDiagrama)
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasMascara (cuatro)
open ReinasC2Respuesta ReinasC2Respuesta.Red Raiz
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

abbrev peso (k : ℕ) (e : At) : Aux := PowerSeries.C ℂ (amplitud Y k e)
abbrev Mat (n : ℕ) (L : Finset ℕ) := Matrix (Ind n L) (Ind n L) Aux

def promedio (k : ℕ) : Mat n L :=
  ∑ e ∈ activos n D L, peso Y k e • M (direccion n L e)

def punta0 (n s : ℕ) (L R C : Finset ℕ) (a : Bool) : Mat n L :=
  M (extremo n s L R C a)

def cortoP (k : ℕ) (t : Perfil) : Mat n L :=
  let T := punta0 n s L R C
  T t.1 * promedio Y k * T t.2

def largoP (k i : ℕ) (t : Perfil) : Mat n L :=
  let T := punta0 n s L R C
  let F := M (fondoMat n s L R C)
  Neg.neg (T t.1 * (promedio Y k * F * promedio Y i + promedio Y i * F * promedio Y k) * T t.2)

theorem corta (k : ℕ) (t : Perfil) :
    (∑ e ∈ activos n D L, peso Y k e • corto n s L R C e t) = cortoP Y k t := by
  simp only [cortoP,corto,promedio,punta0,map_mul,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]

theorem contrae (k i : ℕ) (A B W : Mat n L) :
    (∑ e ∈ activos n D L, peso Y k e •
      ∑ z ∈ activos n D L, peso Y i z •
        (A * M (direccion n L e) * B * M (direccion n L z) * W)) =
    A * promedio Y k * B * promedio Y i * W := by
  rw [promedio,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,promedio,
    Finset.mul_sum,Finset.sum_mul]
  simp only [mul_smul_comm,smul_mul_assoc]

theorem larga (k i : ℕ) (t : Perfil) :
    (∑ e ∈ activos n D L, peso Y k e •
      ∑ z ∈ activos n D L, peso Y i z • largo n s L R C e z t) = largoP Y k i t := by
  simp only [largoP,largo,Raiz.paso,punta0,map_mul,map_add,map_neg,
    mul_neg,neg_mul,smul_neg,smul_add,add_mul,mul_add,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,← Matrix.mul_assoc,← neg_add,contrae]
  apply congrArg Neg.neg
  refine congrArg (fun x : Mat n L => M (extremo n s L R C t.1) * promedio Y k *
    M (fondoMat n s L R C) * promedio Y i * M (extremo n s L R C t.2) + x) ?_
  rw [← contrae]
  simp only [smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun e _ => smul_comm _ _ _

theorem cortaEntrada (k : ℕ) (t : Perfil) (v u : Ind n L) :
    (∑ e ∈ activos n D L, peso Y k e * corto n s L R C e t v u) = cortoP Y k t v u := by
  rw [← corta]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem largaEntrada (k i : ℕ) (t : Perfil) (v u : Ind n L) :
    (∑ e ∈ activos n D L, peso Y k e *
      ∑ z ∈ activos n D L, peso Y i z * largo n s L R C e z t v u) = largoP Y k i t v u := by
  rw [← larga]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

def bloque (k : ℕ) : Matrix (Ind n L) (Ind n L) ℂ :=
  ∑ e ∈ activos n D L, amplitud Y k e • arista n L e

abbrev levanta : Matrix (Ind n L) (Ind n L) ℂ →+* Mat n L :=
  (PowerSeries.C ℂ).mapMatrix

theorem media : ∀ k, promedio Y k = levanta (bloque Y k) := by
  intro k
  apply Matrix.ext
  intro i j
  change _ = PowerSeries.C ℂ (bloque Y k i j)
  simp only [promedio,bloque,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul]
  refine sum_congr rfl fun e _ => congrArg (peso Y k e * ·) ?_
  change O (contacto n e i j) = PowerSeries.C ℂ (relacion n e i j)
  unfold contacto relacion
  split <;> simp

include Y in
theorem intercala (k : ℕ) :
    (U n L R C).transpose * bloque Y k * U n L R C = 0 := by
  simp only [bloque,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  calc
    _ = ∑ e ∈ activos n D L,
          (if Fuente.cuenta R e = 1 then amplitud Y k e else 0) • Red.giro := by
      refine sum_congr rfl fun e he => ?_
      rw [alterna Y he]
      split <;> simp
    _ = 0 := by rw [← sum_smul,Compresion.axial,zero_smul]

theorem absorbe (k : ℕ) :
    campo n s L R C * bloque Y k * campo n s L R C = 0 := by
  let P := U n L R C
  let N := nucleo s
  rw [rangoDos Y]
  calc
    _ = P * N * (P.transpose * bloque Y k * P) * N * P.transpose := by
      simp only [P,N,Matrix.mul_assoc]
    _ = 0 := by rw [show P.transpose * bloque Y k * P = 0 from intercala Y k,
        Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]

theorem puntaT :
    punta0 n s L R C true = -(PowerSeries.X : Aux) • levanta (campo n s L R C) := by
  apply Matrix.ext
  intro i j
  change O (extremo n s L R C true i j) =
    -(PowerSeries.X : Aux) * PowerSeries.C ℂ (campo n s L R C i j)
  simp [extremo,matriz,Ensamble.tipoT,Ensamble.campoT,O,fija,u,Red.campo,mul_comm]

theorem puntaF : punta0 n s L R C false = 1 := by
  apply Matrix.ext
  intro i j
  change O (extremo n s L R C false i j) = _
  simp [extremo,matriz,Ensamble.tipoT,Ensamble.identidadT,Matrix.one_apply,Subtype.val_inj]

theorem base0 :
    M (fondoMat n s L R C) = 1 + punta0 n s L R C true := by
  rw [← puntaF (n:=n) (s:=s) (L:=L) (R:=R) (C:=C),punta0,punta0,← map_add]
  apply congrArg M
  apply Matrix.ext
  intro i j
  simp [fondoMat,extremo,matriz,Ensamble.baseT,Ensamble.tipoT,sub_eq_add_neg]

theorem sinCorto (k : ℕ) : cortoP Y k (true,true) = 0 := by
  simp only [cortoP,puntaT,media,Matrix.smul_mul,Matrix.mul_smul,
    ← map_mul,absorbe, map_zero,smul_zero]

/-- El término del campo en la posición central se anula si al menos
uno de los extremos ya trae el campo de torres. -/
theorem interior (k i : ℕ) (t : Perfil) (ht : t ≠ (false,false)) :
    let T := punta0 n s L R C
    T t.1 * promedio Y k * M (fondoMat n s L R C) * promedio Y i * T t.2 =
    T t.1 * promedio Y k * promedio Y i * T t.2 := by
  let T := punta0 n s L R C
  have cero (j : ℕ) : T true * promedio Y j * T true = 0 := sinCorto Y j
  change T t.1 * promedio Y k * M (fondoMat n s L R C) * promedio Y i * T t.2 = _
  rw [show M (fondoMat n s L R C) = 1 + T true from base0,
    mul_add,mul_one,add_mul,add_mul]
  apply add_eq_left.mpr
  by_cases h : t.1 = true
  · rw [h,cero,zero_mul,zero_mul]
  have h' : t.2 = true := by
    obtain ⟨a,b⟩ := t
    cases a <;> cases b
    · exact (ht rfl).elim
    · rfl
    · exact (h rfl).elim
    · rfl
  rw [h',Matrix.mul_assoc _ (T true) (promedio Y i),Matrix.mul_assoc,cero,mul_zero]

theorem sinInterior (k i : ℕ) (t : Perfil) (ht : t ≠ (false,false)) :
    largoP Y k i t =
    -(punta0 n s L R C t.1 * (promedio Y k * promedio Y i + promedio Y i * promedio Y k) *
      punta0 n s L R C t.2) := by
  simp only [largoP,mul_add,add_mul,← Matrix.mul_assoc,interior Y k i t ht,interior Y i k t ht]

end
end ReinasC2Catalogo.Enlace
