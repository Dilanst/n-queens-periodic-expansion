import ReinasGanancia.Tira
import ReinasGanancia.DerivaTres
import ReinasTaylor.Cierre
namespace ReinasGanancia
open Set ReinasTaylor

theorem precioUniforme : LeyPrecio := precioCon derivaTres
theorem regularCero : LeyCeroTri := ceroCon derivaTres

theorem amplia {a b i : ℝ} {u v f : ℝ → ℝ} (h : Tira a b u v i 0 f) :
    ∃ B F, Entera B F ∧ Igual a b u v i F f := by
  obtain ⟨l,r,hlr,hmap,B,hf⟩ := h
  obtain ⟨F,hF,he⟩ := extension (B := B) (f := f) hlr hf
  exact ⟨B,F,hF,fun x hx z hz => he _ (hmap x hx z hz)⟩

theorem subeReg {a b : ℝ} {f g : ℝ → ℝ} {p : ℕ}
    (hf : Reg a b p f) (hd : Deriva a b f g) (hg : Reg a b p g) : Reg a b (p+1) f := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  exact ⟨max B C,aumenta (p := 0) (baseSuave hB) (le_max_left _ _),g,hd,
    aumenta hC (le_max_right _ _)⟩

/-- Recurrencia en la carta. Las tres integrales derivadas usan una
permutación de los mismos factores. Solo se prolongan valores y primera
derivada, los demás órdenes se leen en el intervalo de la rama. -/
theorem ganaTri : LeyTri := by
  intro p
  induction p with
  | zero =>
    intro a b l r s t i j k u v f g h I R hf hg hh hi
    obtain ⟨B,F,hF,ef⟩ := amplia hf
    obtain ⟨C,G,hG,eg⟩ := amplia hg
    obtain ⟨D,H,hH,eh⟩ := amplia hh
    obtain ⟨M,hM,hh0⟩ := regularCero (i := i) (j := j) (k := k) R hF.1 hG.1 hH.1
    have ha := hh0 F G H I hF hG hH (sustituirTira ef eg eh hi)
    exact ⟨2*M,traza (anterior hM ha)⟩
  | succ p ih =>
    intro a b l r s t i j k u v f g h I R hf hg hh hi
    have hi0 := ih R (bajaT hf) (bajaT hg) (bajaT hh) hi
    obtain ⟨B,F,dF,hF,ef,hf1,hf2⟩ := proyecta hf
    obtain ⟨C,G,dG,hG,eg,hg1,hg2⟩ := proyecta hg
    obtain ⟨D,H,dH,hH,eh,hh1,hh2⟩ := proyecta hh
    obtain ⟨X,Y,Z,hX,hY,hZ,der⟩ := derivaTres R hF hG hH (sustituirTira ef eg eh hi)
    have hx := ih R hf2 (bajaT hg1) (bajaT hh1) hX
    have hy := ih R hg2 (bajaT hf1) (bajaT hh1) hY
    have hz := ih R hh2 (bajaT hf1) (bajaT hg1) hZ
    have hu := tresExtremos hf1 hg1 hh1 s u R.iz 0 ⟨le_rfl,zero_le_one⟩ (by intro; ring)
    have hv := tresExtremos hf1 hg1 hh1 t v R.de 1 ⟨zero_le_one,le_rfl⟩ (by intro; ring)
    have hr := regSuma (regSuma (regSuma (regSuma
      (regMul (regK a b (p+1) i) hx) (regMul (regK a b (p+1) j) hy))
      (regMul (regK a b (p+1) k) hz)) (regMul (regK a b (p+1) t) hv))
      (regMul (regK a b (p+1) (-s)) hu)
    apply subeReg hi0 der
    simpa only [sub_eq_add_neg,neg_mul] using hr

end ReinasGanancia
