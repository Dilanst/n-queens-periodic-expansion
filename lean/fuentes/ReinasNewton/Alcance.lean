import ReinasNewton.AlcanceMeta
import ReinasNewton.Criterio
import ReinasNewton.Serie
import ReinasNewton.RedFija
import ReinasNewton.Uniforme
import ReinasNewton.Hojas
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

open ReinasOperador

theorem productosFijos : LeyRedFija := redFija serieFija
theorem productoInicial : LeyRedPrimerPaso := redPrimerPaso serieFija inicioFijo

theorem arboles {F : Perfil} {X : ∀ n, Tabla n} {Y : Caminos}
    (hf : Fisico F) (hg : Normal F)
    (hx : ∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) :
    TodasLasHojas F X Y := by
  intro l d a b U V W c
  have ha (n : ℕ) (hn : 128 ≤ n) : U n = 1/(d:ℝ) + bordeClase b n / n := by
    have hp : 0 < n := by omega
    have hr : (0:ℝ) < d := by exact_mod_cast b.r.pos
    have hn' : (0:ℝ) < n := by exact_mod_cast hp
    unfold U lecturaArbol
    rw [poda a _ _ _ (X:=X) hp (hx n hn).1,normalizada,
      Fin.sum_univ_eq_sum_range (marcaClase b),cuentaClase,pow_one]
    field_simp
  have hb : c 1 = bordeClase b := bordeDeUna b
  refine ⟨by rw [hb]; exact periodoBorde b,ha,
    hojasClase hf hg hx a b 1 3 (by decide),?_⟩
  intro q
  have hu : Corte U c q := by
    apply pasaCorte _ (corteExactoClases b.r.pos (fun _ : Unit => b) (X:=X)
      (fun i h => (hx i h).1) q)
    refine ⟨0,128,le_rfl,?_⟩
    intro n hn hp
    simp only [ha n hn,valorRedClases _ (hx n hn).1 hp,Fintype.prod_unique,sub_self,
      abs_zero,zero_div,le_refl]
  have hr := ramaConstante (F:=F) hu (iniciaCoefClases (fun _ : Unit => b))
  refine ⟨hu,hr,hojasClase hf hg hx a b _ _ (Nat.lt_pow_succ_log_self (by decide) q),?_⟩
  obtain ⟨_,_,_,_,h⟩ := productosFijos hf hg (q/2)
  let S (n : ℕ) := (univ : Finset (Fin n)) ×ˢ (univ : Finset (Fin l → Fin n))
  let w := fun (n : ℕ) (z : Fin n × (Fin l → Fin n)) => marcaClase b z.1.val
  have ht (n : ℕ) (_ : n ≥ 128) (_ : 0 < n) : ((S n).card:ℝ) ≤ 1*(n:ℝ)^(1+l) := by
    simp only [S,card_product,card_univ,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow,pow_add,pow_one,one_mul,le_refl]
  have hw (n : ℕ) (_ : n ≥ 128) (_ : 0 < n) (z) (_ : z ∈ S n) : |w n z| ≤ 1 := by
    simp only [w,marcaClase]
    split <;> norm_num
  have htr := h (ι:=fun n => Fin n × (Fin l → Fin n)) (S:=S) univ
    (w:=w) (aristas a) (d:=1+l) (X:=X) (Y:=Y) (M:=128)
    zero_le_one zero_le_one (fun n hn _ => hx n hn) ht hw q (by omega)
  exact ⟨(htr.2.2.2 c).mpr hu,htr.2.2.1.mpr hr⟩

theorem alcance : LeyAlcance := by
  obtain ⟨F,Y,_,hf,hg,hy,_,h⟩ := realizaD
  obtain ⟨X',_,_,he⟩ := discretos
  have hX (n : ℕ) (hn : 128 ≤ n) :
      Exacta (X' n) ∧ (X' n).r = (X' n).c ∧ Trayecto F n (Y n) :=
    ⟨(he n hn).1,(he n hn).2.1,hy n (by omega)⟩
  exact ⟨F,X',Y,hf,hg,hy,fun n hn => ⟨(hX n hn).1,(hX n hn).2.1⟩,h,
    cortesClases hf hg hX,arboles hf hg hX⟩

end
end ReinasNewton
