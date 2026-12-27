import ReinasC2Paso.Ensamble
import ReinasUnica.Caminos

/-! Camino abierto de sitios cuadráticos. La dirección de un emparejamiento
se lee desde la boca inicial. El primer y último tramo conservan sus
indicadores y se suman los dos grados como series antes de evaluarlos. -/
namespace ReinasC2Absorcion.Caminos
open Finset ReinasUnica ReinasCorrespondencia ReinasRecorte
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasMarca
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2600

variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)

/-- Etiquetas de ambos puertos de cada tramo, en orden de recorrido.
Se permiten repeticiones, también en las dos bocas exteriores. -/
def orden {k : ℕ} (C : Abierto k) :
    (PuertoDoble k → S) ≃ (Fin (k+1) → S × S) :=
  let c := cierra k C
  let r := inicio k
  (reparte c r).trans
    ((Equiv.arrowProdEquivProdArrow _ (fun _ => ↥S) (fun _ => ↥S)).symm.trans
      (Equiv.arrowCongr (ReinasMarca.lectura c r).1.symm (Equiv.refl _)))

theorem parLeido {k : ℕ} (C : Abierto k) (u : PuertoDoble k → S) (j : Fin (k+1)) :
    let c := cierra k C
    let x := sale (ReinasMarca.lectura c (inicio k)) j
    orden S C u j = (u x, u (C.val x)) := by
  let c := cierra k C
  let r := inicio k
  let v := (ReinasMarca.lectura c r).1 j
  change (u (boca c r v), u (C.val (boca c r v))) = _
  unfold v
  rw [bocaLeida]

/-- La restricción exterior se aplica a los dos puertos originales. -/
theorem terminales {k : ℕ} (C : Abierto k) (u : PuertoDoble k → S) :
    ((orden S C u 0).1,(orden S C u (Fin.last k)).2) =
      (u (inicio k),u (ReinasUnica.terminal k)) := by
  have hl : Fin.last k + 1 = (0 : Fin (k+1)) := by
    rw [← Fin.natCast_eq_last, ← Nat.cast_succ, Fin.natCast_self]
  have hx := avanzaLectura (cierra k C) (inicio k) (Fin.last k)
  rw [hl] at hx
  have he : C.val (sale (ReinasMarca.lectura (cierra k C) (inicio k)) (Fin.last k)) =
      ReinasUnica.terminal k := by
    have ht := congrArg opuesto hx
    rw [ReinasMarca.paso,dosOpuestos] at ht
    exact ht
  simp only [parLeido,he]
  rfl

/-- Cada factor interior usa las dos bocas de un mismo sitio.
Las bocas inicial y terminal se unen sólo para numerar, sin peso de sitio. -/
theorem dosBocasDelSitio {k : ℕ} (C : Abierto k) (u : PuertoDoble k → S)
    (i : Fin k) :
    let c := cierra k C
    let x := C.val (sale (ReinasMarca.lectura c (inicio k)) i.castSucc)
    ((orden S C u i.castSucc).2, (orden S C u i.succ).1) = (u x,u (opuesto x)) := by
  have hs : i.castSucc + 1 = i.succ := by
    rw [← natFin i.castSucc, ← Nat.cast_succ]
    exact natFin i.succ
  have hx := avanzaLectura (cierra k C) (inicio k) i.castSucc
  rw [hs] at hx
  simp only [parLeido,← hx]
  rfl

/-- Producto del recorrido. En el paso de longitud cero sólo se usa
el indicador inicial. El terminal se introduce al añadir el último sitio. -/
def recorrido (p : Bool → Dos) :
    (k : ℕ) → (Bool → Dos) → S → S → (Fin (k+1) → S × S) → Dos
  | 0, _, i, j, u => if u 0 = (i,j) then tramo β p i j else 0
  | k+1, q, i, j, u =>
    let v := (u (Fin.last k).castSucc).2
    let w := u (Fin.last (k+1))
    if w.2 = j then
      recorrido p k 1 i v (Fin.init u) * sitio δ v w.1 * tramo β q w.1 j
    else 0

theorem salida (p q : Bool → Dos) (k : ℕ) (i j : S) (u : Fin (k+1) → S × S)
    (h : j ≠ (u (Fin.last k)).2) :
    recorrido S β δ p k q i j u = 0 := by
  cases k with
  | zero =>
    have hn : u 0 ≠ (i,j) := fun e => h (congrArg Prod.snd e).symm
    rw [recorrido,if_neg hn]
  | succ k =>
    rw [recorrido]
    exact if_neg (Ne.symm h)

theorem prolongacion (p q : Bool → Dos) (k : ℕ) (i j x : S) (u : Fin (k+1) → S × S) :
    recorrido S β δ p (k+1) q i j (Fin.snoc u (x,j)) =
      (∑ v : S, recorrido S β δ p k 1 i v u * sitio δ v x) * tramo β q x j := by
  rw [sum_eq_single (u (Fin.last k)).2]
  · rw [recorrido]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.init_snoc, if_true]
  · intro v _ h
    rw [salida S β δ p 1 k i v u h, zero_mul]
  · simp

theorem sumaRecorrido (p : Bool → Dos) (k : ℕ) (q : Bool → Dos) (i j : S)
    (hq : k = 0 → q = 1) :
    (∑ u : Fin (k+1) → S × S, recorrido S β δ p k q i j u) =
      cadena S β δ p q k i j := by
  induction k generalizing q i j with
  | zero =>
    rw [hq rfl,primera]
    rw [sum_eq_single (fun _ => (i,j))]
    · simp [recorrido]
    · intro u _ hu
      have hn : u 0 ≠ (i,j) := by
        intro he
        apply hu
        funext x
        have hx : x = 0 := by omega
        exact (congrArg u hx).trans he
      rw [recorrido,if_neg hn]
    · simp
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k+1+1) => S × S))
      (fun u => recorrido S β δ p (k+1) q i j u),Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    change (∑ x : S, ∑ y : S, ∑ u : Fin (k+1) → S × S,
      recorrido S β δ p (k+1) q i j (Fin.snoc u (x,y))) = _
    change (∑ x : S, ∑ y : S, ∑ u : Fin (k+1) → S × S,
      recorrido S β δ p (k+1) q i j (Fin.snoc u (x,y))) =
      (matriz S (cadena S β δ p q (k+1))) i j
    rw [anadeMat,Matrix.mul_apply]
    apply sum_congr rfl
    intro x _
    rw [sum_eq_single j]
    · simp_rw [prolongacion]
      rw [← sum_mul,sum_comm,Matrix.mul_apply]
      congr 1
      apply sum_congr rfl
      intro v _
      rw [← sum_mul]
      exact congrArg (fun z : Dos => z * sitio δ v x) (ih 1 i v (fun _ => rfl))
    · intro y _ hy
      apply sum_eq_zero
      intro u _
      rw [recorrido]
      simp only [Fin.snoc_last,if_neg hy]
    · simp

def peso (t : Perfil) (i j : S) {k : ℕ} (C : Abierto (k+1)) (u : PuertoDoble (k+1) → S) : Dos :=
  recorrido S β δ (punta t.1) (k+1) (punta t.2) i j (orden S C u)

theorem unCamino (l : ℕ) (t : Perfil) (i j : S) (C : Abierto (l+1)) :
    (∑ u : PuertoDoble (l+1) → S, peso S β δ t i j C u) =
      cadena S β δ (punta t.1) (punta t.2) (l+1) i j := by
  exact (Equiv.sum_comp (orden S C)
    (recorrido S β δ (punta t.1) (l+1) (punta t.2) i j)).trans
      (sumaRecorrido S β δ _ _ _ _ _ (by simp))

def normaliza (k : ℕ) : Dos := fija ((2^k * (k.factorial:ℂ))⁻¹)

def suma (l : ℕ) (t : Perfil) (i j : S) : Dos :=
  normaliza (l+1) * ∑ C : Abierto (l+1), ∑ u : PuertoDoble (l+1) → S, peso S β δ t i j C u

theorem porLongitud (l : ℕ) (t : Perfil) (i j : S) :
    suma S β δ l t i j = cadena S β δ (punta t.1) (punta t.2) (l+1) i j := by
  unfold suma
  simp_rw [unCamino]
  rw [sum_const,card_univ,nsmul_eq_mul,cuentaAbiertos,normaliza,← mul_assoc]
  have h : ((2:ℂ)^(l+1) * ((l+1).factorial:ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (Nat.factorial_pos (l+1)).ne')
  rw [← map_natCast fija,← map_mul]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,inv_mul_cancel₀ h,map_one,one_mul]

def emparejada (E : MatPaq) (N : ℕ) (t : Perfil) (i j : S) : Dos :=
  directa (punta t.1) (punta t.2) E i j +
    ∑ l ∈ range N, (-1 : Dos)^l * suma S β δ l t i j

theorem absorbe (E : MatPaq) (N : ℕ) (t : Perfil) (i j : S) :
    emparejada S β δ E N t i j = matrizFinita S β δ E N t i j := by
  rw [← finita,leePerfil,abre,emparejada]
  simp_rw [porLongitud]

theorem coeficiente (E : MatPaq) (N : ℕ) (t : Perfil) (i j : S) (a g : ℕ) :
    lee (emparejada S β δ E N t i j) a g = tabla S β δ E N t i j a g := by
  rw [absorbe,← finita,leeDos]

section Fisica
open ReinasRamas ReinasRefina ReinasDiscos ReinasNexos ReinasMetas.Exterior
open ReinasInserta
variable {n s J p : ℕ} {b B₀ K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B₀ K r U L R C w)

/-- Identificación con la entrada del motor antes de aplicar el signo
del par de terminales. No hay hipótesis de coincidencia de pesos. -/
theorem fisico (t : Perfil) (i j : ↥(soporte n L)) :
    emparejada (soporte n L) (tramosTorres (soporte n R) (soporte n C) s)
      (indice Y) (eTorres (soporte n R) (soporte n C) s) (ordenInsercion J n) t i j =
    tablaCampo (Balance.motor Y).etiquetas t i j := by
  rw [absorbe,coincide Y t i j,finita]

end Fisica

end
end ReinasC2Absorcion.Caminos
