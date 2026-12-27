import ReinasTramo.PerfilRama
namespace ReinasTramo
open Finset ReinasPuente ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEquilibrio ReinasEstabilidad ReinasEnergia ReinasMomentos ReinasNewton
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {n : ℕ}

/-- Las casillas se normalizan por n. Una vacante de una diagonal conserva su masa. -/
def escalaT (a : Ind n (raiz n)) : ℝ :=
  if (inc n (raiz n) a).card = 4 then (n:ℝ) else 1

theorem bandaRealC (hn : 0 < n) {x : Tabla n} (hx : Exacta x)
    {v : Indice n → ℂ} (hvb : bolaC (radioC bajo alto) v) (i : Indice n) :
    bajo/2 ≤ (masaC (levanta x) v i).re := by
  let y := levanta x
  have hR := (bolaCerrada bajoPos altoPos).1
  have h : ‖v i - proyC y v i‖ ≤ 1/2 :=
    (bolaProyC hn bajoPos altoPos (bandaLevanta hx) hR.le hvb i).2.trans radioMedio
  have hm : -((1:ℝ)/2) ≤ (v i - proyC y v i).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  have hl : bajo ≤ Real.exp (y i) := (bandaLevanta hx i).1
  change bajo/2 ≤ ((Real.exp (y i) : ℂ) * (1 + (v i - proyC y v i))).re
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,
    Complex.add_re,Complex.one_re]
  rw [div_eq_mul_one_div]
  exact mul_le_mul hl (by linarith only [hm]) (by norm_num) (Real.exp_pos _).le

theorem pequenoC {z u : ℂ} (hz : ‖z‖ ≤ radioT bajo alto) (hu : ‖u‖ ≤ 2*alto) :
    ‖z*u‖ ≤ 1/100 := by
  have hR := (bolaCerrada bajoPos altoPos).1
  have h1 : 1 ≤ amplificaC bajo alto := by
    have h₁ := altoPos
    have h₂ := bajoPos
    unfold amplificaC
    exact le_add_of_nonneg_right (by unfold tasa; positivity)
  have hr := (le_mul_of_one_le_left hR.le h1).trans radioMedio
  have ha := altoPos
  rw [norm_mul]
  refine (mul_le_mul hz hu (norm_nonneg _) ((norm_nonneg _).trans hz)).trans ?_
  unfold radioT
  rw [show radioC bajo alto / (100*alto) * (2*alto) = radioC bajo alto / 50 by
    field_simp; ring]
  linarith only [hr]

/-- La rama holomorfa ya construida por Picard coincide con la elección del
predictor en todo el segmento real del disco. Los denominadores y la parte
real de las masas están controlados en el disco complejo cerrado. -/
theorem discoPerfil (hn : 128 ≤ n) :
    ∃ f : Ind n (raiz n) → ℂ → ℂ,
      (∀ a, AnalyticOnNhd ℂ (f a) discoP) ∧
      (∀ z : ℂ, ‖z‖ ≤ radioT bajo alto → ∀ a,
        bajo/2 ≤ (f a z).re ∧ ‖f a z‖ ≤ 2*alto ∧ ‖z * f a z‖ ≤ 1/100) ∧
      ∀ t : ℝ, |t| ≤ radioT bajo alto →
        EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t) ∧
          ∀ a, f a t = ((escalaT a * familiaRaiz n t a:ℝ):ℂ) := by
  obtain ⟨F,X,C,_,_,_,hx⟩ := ReinasEstabilidad.casoFisico
  have hp : 0 < n := by omega
  have h := (hx n hn).1
  obtain ⟨v,hv,ha,_⟩ := analiticaP.2 hp h
  refine ⟨fun a z => masaC (levanta (X n)) (v z) (claveT hp a),
    fun a => (ha (claveT hp a)).2.2,?_,?_⟩
  · intro z hz a
    have hu := ((hv z hz).2.2 (claveT hp a)).2.2
    exact ⟨bandaRealC hp h (hv z hz).1 _,hu,pequenoC hz hu⟩
  · intro t ht
    have ht' : ‖(t:ℂ)‖ ≤ radioT bajo alto := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using ht
    obtain ⟨hs,he⟩ := puntoComunReal hp h ht (hv _ ht').1 (hv _ ht').2.1
    refine ⟨hs,fun a => ?_⟩
    unfold escalaT
    rw [← (tipoSobre hp a).1]
    exact he a

theorem existeEscalaDisco (hn : 128 ≤ n) (t : ℝ) (ht : |t| ≤ radioT bajo alto) :
    EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t) ∧
      ∀ a, bajo/2 ≤ escalaT a * familiaRaiz n t a ∧
        escalaT a * familiaRaiz n t a ≤ 2*alto := by
  obtain ⟨f,_,hb,hr⟩ := discoPerfil hn
  refine ⟨(hr t ht).1,?_⟩
  intro a
  have ht' : ‖(t:ℂ)‖ ≤ radioT bajo alto := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using ht
  obtain ⟨hl,hu,_⟩ := hb t ht' a
  rw [(hr t ht).2 a,Complex.ofReal_re] at hl
  rw [(hr t ht).2 a,Complex.norm_real,Real.norm_eq_abs] at hu
  exact ⟨hl,(le_abs_self _).trans hu⟩

theorem existeEscala : LeyExisteEscala := by
  refine ⟨radioT bajo alto,analiticaP.1,128,?_⟩
  intro n hn _ t ht
  exact ⟨familiaRaiz n t,(existeEscalaDisco hn t ht.le).1⟩

end
end ReinasTramo
