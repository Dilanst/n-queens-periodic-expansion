import ReinasTercero.PerfilRegularC
import ReinasTercero.PerfilRegularE
import ReinasMalla.DebilFuerte
import ReinasMalla.Gana

/-! # Los factores del perfil y las columnas de las potencias son regulares: `LeyPerfilRegular`. Demostrada.

La clase C³ en cada tramo sale de `regularidad` para los factores y de `potencias` para las columnas; las dos
diferencias a cada lado del muro, de `pr_factor` y `pr_columnas`; y `pr_regular` lo lee en los nodos. Las mallas
son los cortes artificiales de la biblioteca: 1/12³ en los factores y 1/12^S en las columnas. -/
namespace ReinasTercero
open Set ReinasCoste ReinasTaylor ReinasGanancia ReinasOperador ReinasL2 ReinasMalla
noncomputable section

variable {P : Perfil}

/-- El factor de una línea es el de su hoja, en el nodo. -/
theorem pr_fac (P : Perfil) (F : Fam) (n : ℕ) (v : ℤ) :
    ma_Fac P n (F,v) = ga_factor P (hojaL F 0) (((v:ℝ)+ReinasMalla.paso F/2)/n) := by
  cases F
  · change P.fila _ = P.fila _; simp [ReinasMalla.paso]
  · change P.columna _ = P.columna _; simp [ReinasMalla.paso]
  · change P.resta _ = P.resta _; simp [ReinasMalla.paso]
  · change P.suma _ = P.suma _; simp [ReinasMalla.paso]

/-- En cada tramo de la malla 1/12³ el factor es la restricción de una función C³ de toda la recta. -/
theorem pr_factorTramo (hp : Fisico P) (i : Fin 6) (k : ℤ) (h1 : iniZ i*(12^3:ℕ) ≤ k)
    (h2 : k+1 ≤ finZ i*(12^3:ℕ)) : ∃ g : ℝ → ℝ, ContDiff ℝ 3 g ∧
      ∀ s ∈ Icc ((k:ℝ)/((12^3:ℕ):ℝ)) (((k:ℝ)+1)/((12^3:ℕ):ℝ)), ga_factor P i s = g s := by
  have hm : (0:ℝ) < ((12^3:ℕ):ℝ) := by positivity
  have h1' : (iniZ i:ℝ) ≤ (k:ℝ)/((12^3:ℕ):ℝ) := by rw [le_div_iff₀ hm]; exact_mod_cast h1
  have h2' : ((k:ℝ)+1)/((12^3:ℕ):ℝ) ≤ finZ i := by rw [div_le_iff₀ hm]; exact_mod_cast h2
  have hab : (k:ℝ)/((12^3:ℕ):ℝ) < ((k:ℝ)+1)/((12^3:ℕ):ℝ) := div_lt_div_of_pos_right (by linarith) hm
  have hr := ga_campoFactor (regularidad hp 3) i _ _ h1' hab.le h2' (limpioTramo (12^3) (by positivity) k)
  obtain ⟨g,hg,he⟩ := leyDebilFuerte (f := ga_factor P i) hab fun u =>
    regIgual (regMul (regK _ _ 3 u) hr) fun x _ => by simp [mul_comm]
  exact ⟨g,by exact_mod_cast hg,he⟩

/-- En cada tramo de la malla 1/12^S la columna de K^(S+1) es la restricción de una curva C³. -/
theorem pr_columnaTramo (hp : Fisico P) {S : ℕ} (hS : 3 ≤ S) (i : Fin 6) (k : ℤ) (h1 : iniZ i*(12^S:ℕ) ≤ k)
    (h2 : k+1 ≤ finZ i*(12^S:ℕ)) : ∃ g : ℝ → Espacio, ContDiff ℝ 3 g ∧
      ∀ s ∈ Icc ((k:ℝ)/((12^S:ℕ):ℝ)) (((k:ℝ)+1)/((12^S:ℕ):ℝ)),
        ((operador hp)^(S+1)) (columnas P (i,s)) = g s := by
  have hm : (0:ℝ) < ((12^S:ℕ):ℝ) := by positivity
  push_cast at h1 h2
  obtain ⟨g,hg,he⟩ := potencias leyDebilFuerte leyGana hp S i k h1 h2
  have h3 : ((3:ℕ):ℕ∞) ≤ (S:ℕ∞) := by exact_mod_cast hS
  refine ⟨g,hg.of_le (WithTop.coe_le_coe.mpr h3),fun s hs => he s ?_ ?_⟩
  · have := (div_le_iff₀ hm).mp hs.1
    push_cast at this; linarith
  · have := (le_div_iff₀ hm).mp hs.2
    push_cast at this; linarith

theorem leyPerfilRegular : LeyPerfilRegular := by
  intro P hp
  refine ⟨fun F => ⟨pr_mallas F (12^3),pr_mallasDir (by norm_num),?_⟩,fun S hS F e =>
    ⟨pr_mallas F (12^S),pr_mallasDir (by positivity),?_⟩⟩
  · obtain ⟨B,hB⟩ := pr_ceros hp
    obtain ⟨C,hC⟩ := pr_factor hp hB
    obtain ⟨b0,b1,b2⟩ := pr_cotaFactor hB (hojaL F 0)
    have hC0 : 0 ≤ C := (hC 0 0 1 ⟨rfl,rfl⟩).pos
    simp only [pr_fac]
    exact pr_regular (C := B+C) (by positivity) (fun s hs => (b1 s hs).trans (by linarith))
      (fun s hs t ht => (b2 s hs t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
      (fun a b h => (hC _ a b h).sube (by linarith)) (by norm_num) (pr_factorTramo hp _)
  · obtain ⟨T,rfl⟩ : ∃ T, S = T+1 := ⟨S-1,by omega⟩
    obtain ⟨C,hC,c0,c1,c2⟩ := pr_columnas hp T
    exact pr_regular (φ := fun s => ((operador hp)^(T+1+1)) (columnas P (hojaL F e,s))) hC (c0 _) (c1 _) (c2 _)
      (by positivity) (pr_columnaTramo hp hS _)

end
end ReinasTercero
#print axioms ReinasTercero.leyPerfilRegular
