import ReinasLlegadaSeis.ControlLlegada

/-!
# Control de normalización del potencial

`potBalance` sólo depende de las masas en los átomos libres y vale log(s!/s^s) en el fondo de torres, como pide
`ins_campos.tex` (P_J(T_s) = log(s!/s^s)).
-/

namespace ReinasLlegadaSeis
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasRefina (ejesF ejesC)
open ReinasMetas.Exterior (soporte viva)
open ReinasC2Pesos.Torres (lineas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n J : ℕ} {U : Atomos} {L : Finset ℕ} {q q' : Finset ℕ → ℝ}

theorem gramIgual (h : ∀ a ∈ fibrasFila U L, q a = q' a) : gramMasas n U L q = gramMasas n U L q' := by
  unfold gramMasas ReinasFibras.Tubo.soporteGram ReinasDiscos.gramCorregida
  congr 1
  funext i j
  refine sum_congr rfl fun a ha => ?_
  have hv : viva L (fun a _ => (q a : ℂ)) a 0 = viva L (fun a _ => (q' a : ℂ)) a 0 := by
    unfold viva
    split
    · exact congrArg Complex.ofReal (h a ha)
    · rfl
  rw [hv]

theorem lazosIgual (h : ∀ a ∈ fibrasFila U L, q a = q' a) :
    lazosMasas J n U L q = lazosMasas J n U L q' := by
  have hs : sitiosMasas n U L q = sitiosMasas n U L q' := by
    funext F i j z
    unfold sitiosMasas ReinasMetas.Exterior.sitio
    split
    next hc => exact congrArg Complex.ofReal (h _ hc)
    next => rfl
  have ha : aristasMasas n U L q = aristasMasas n U L q' := by
    funext i j z
    unfold aristasMasas
    rw [gramIgual h]
  unfold lazosMasas
  rw [hs,ha]

theorem balanceIgual (h : ∀ a ∈ fibrasFila U L, q a = q' a) : potBalance J n U L q = potBalance J n U L q' := by
  unfold potBalance
  rw [gramIgual h,lazosIgual h,sum_congr rfl fun a ha => congrArg (· - masasFondo n L a) (h a ha)]

/-- En el fondo de torres quedan la constante de referencia y ningún lazo. -/
theorem balanceFondo (H : FondoAxial U L (ejesF n L) (ejesC n L) (talla n L)) (hs : 0 < talla n L) :
    potBalance J n U L (masasFondo n L) = logUnif (talla n L) := by
  have hs' : (0:ℝ) < talla n L := by exact_mod_cast hs
  have ho : OrigenPlano U L (ejesF n L) (ejesC n L) (talla n L) (fun a _ => (masasFondo n L a : ℂ)) :=
    fun _ _ => rfl
  have hdet : (gramMasas n U L (masasFondo n L)).det = 2 := by
    unfold gramMasas ReinasFibras.Tubo.soporteGram
    rw [ReinasMetas.Exterior.fondoGram n H (ReinasMetas.Exterior.origenVivo ho)]
    exact (ReinasDiscos.fondoTorresCompleto (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L)) hs'
      (ReinasMetas.Exterior.restringe n H.filas) (ReinasMetas.Exterior.restringe n H.cols)
      (ReinasMetas.Exterior.separadas n H.separa) (by rw [ReinasMetas.Exterior.cardinal,H.nr])
      (by rw [ReinasMetas.Exterior.cardinal,H.nc])).1
  unfold potBalance
  rw [hdet]
  simp

/-- P_J(U_s) = log(s!/s^s). -/
theorem valorUniforme {s : ℕ} (hs : 0 < s) : valorHoja J (fun _ _ : Fin s => (s:ℝ)⁻¹) = logUnif s := by
  have ht : talla s (lineas s) = s := by
    rw [talla,filasHoja]
    exact (ReinasC2Pesos.Torres.fondo s).nr
  have H : FondoAxial (catalogo s (lineas s)) (lineas s) (ejesF s (lineas s)) (ejesC s (lineas s))
      (talla s (lineas s)) := by
    rw [ht,catalogoHoja,filasHoja,columnasHoja]
    exact ReinasC2Pesos.Torres.fondo s
  have hq : ∀ a ∈ fibrasFila (catalogo s (lineas s)) (lineas s),
      masasHoja (fun _ _ : Fin s => (s:ℝ)⁻¹) a = masasFondo s (lineas s) a := by
    intro a ha
    have h := (mem_filter.mp ha).1
    rw [catalogoHoja] at h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    have hp : parOrigen (ejesF s (lineas s)) (ejesC s (lineas s)) (ReinasSaldo.Torres.par s x) := by
      rw [filasHoja,columnasHoja]
      exact ⟨x.1.val,mem_image_of_mem _ (mem_univ x.1),s+x.2.val,mem_image_of_mem _ (mem_univ x.2),rfl⟩
    rw [masasHoja,(ReinasSaldo.Torres.inyectiva (le_refl s)).extend_apply,masasFondo,precioOrigen,if_pos hp,ht]
  rw [valorHoja,balanceIgual hq,balanceFondo H (by rw [ht]; exact hs),ht]

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.valorUniforme
