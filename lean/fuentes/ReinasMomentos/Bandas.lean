import ReinasMomentos.BandasFila
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset ReinasGanancia ReinasEstabilidad
noncomputable section
set_option maxHeartbeats 1800000


theorem centroEspejo {n : ℕ} (i : Fin n) :
    ∃ j : Fin n, medio j = 1 - medio i := by
  let j : Fin n := ⟨n-1-i.val,by omega⟩
  have h : (j.val:ℝ) + 1 + i.val = n := by
    exact_mod_cast (show j.val + 1 + i.val = n by dsimp [j]; omega)
  have hp : (0:ℝ) < n := by exact_mod_cast i.pos
  refine ⟨j,?_⟩
  unfold medio
  field_simp
  linarith

theorem ordenCentro {n : ℕ} {i j : Fin n} (hij : i ≤ j) : medio i ≤ medio j := by
  have h : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
  exact div_le_div_of_nonneg_right (by linarith only [h]) (Nat.cast_nonneg _)

theorem cruzPorFila {F : Perfil} {I J M} (h : CruzFisica F I J M)
    {n : ℕ} (i : Fin n) :
    |centroS (doblePeso F (medio i)) n - (I (medio i) + J (medio i)/(n:ℝ)^2)| ≤
      12*M/(n:ℝ)^4 := by
  obtain ⟨j,ej⟩ := centroEspejo i
  have hj := h.filas _ (limitesS i)
  dsimp only at hj
  rw [← ej] at hj
  rcases le_total i j with h₁|h₁
  · rw [min_eq_left (ordenCentro h₁),max_eq_right (ordenCentro h₁)] at hj
    obtain ⟨L,C,R,hh,hI,hJ⟩ := hj
    rw [hI,hJ]
    exact tresTramos i j h₁ hh
  · rw [min_eq_right (ordenCentro h₁),max_eq_left (ordenCentro h₁)] at hj
    obtain ⟨L,C,R,hh,hI,hJ⟩ := hj
    rw [hI,hJ]
    exact tresTramos j i h₁ hh

theorem muestraDoblePeso {F : Perfil} {Y : Caminos} (hf : Fisico F) (hg : Normal F)
    {n : ℕ} (hn : 0 < n) (ht : Trayecto F n (Y n)) :
    masaInicialDos Y n = cuadradoS (doblePeso F) n := by
  unfold masaInicialDos masaCuadrada cuadradoS centroS
  simp only [aprox,(fotoInicial hf hg hn ht).1,peso,doblePeso,← sum_div,div_div,pow_two]

theorem mediasAPiezas {p : ℕ} {f : ℝ → ℝ} (h : DosMitades (p+1) f) :
    Piezas p (centroS f) := by
  obtain ⟨A,h₀,h₁⟩ := h
  rw [← sumaMismoS]
  apply divide
  intro i hi hj
  change 0 ≤ i at hi
  change i < 2 at hj
  refine Piezas.tramo _ _ A (ReinasTaylor.uniforme (datosRed _).1 ?_)
  rcases show i = 0 ∨ i = 1 by omega with h|h <;> subst i
  · convert h₀ using 1 <;> norm_num [ReinasGanancia.celda,centrosClase,Malla.iz,Malla.de]
  · convert h₁ using 1 <;> norm_num [ReinasGanancia.celda,centrosClase,Malla.iz,Malla.de]

theorem cruzFisica : LeyCruzFisica := by
  intro F Y hf hg ht I J M h
  have hr (n : ℕ) (hn : 128 ≤ n) :
      |masaInicialDos Y n - (centroS I n + centroS J n/(n:ℝ)^2)| ≤ 12*M/(n:ℝ)^4 := by
    have hp : 0 < n := by omega
    rw [muestraDoblePeso hf hg hp (ht n hn)]
    exact mediaRestaS hp (cruzPorFila h)
  let S : ℕ → ℕ → ℝ := fun i => if i = 0 then centroS I else centroS J
  have he : ErrorO 4 (fun n => masaInicialDos Y n - sumaMalla (enPares S) 3 n) := by
    refine ⟨12*M,128,mul_nonneg (by norm_num) h.noNeg,?_⟩
    intro n hn _
    have hs : sumaMalla (enPares S) 3 n = centroS I n + centroS J n / (n:ℝ)^2 := by
      rw [sumaPares]
      norm_num [sum_range_succ,S]
    simpa only [hs] using hr n hn
  have hc (a b : ℕ → ℕ → ℝ) (ha : Corte (centroS I) a 3) (hb : Corte (centroS J) b 1) :
      Corte (masaInicialDos Y) (dosTerminos a b) 3 :=
    (recobraMomento he ha (hb.1 0 (by decide)) (hb.1 1 le_rfl)).2 hb
  refine ⟨hr,hc,?_⟩
  intro h₀ h₁
  obtain ⟨a,ha⟩ := piezas (mediasAPiezas (p:=3) h₀)
  obtain ⟨b,hb⟩ := piezas (mediasAPiezas (p:=1) h₁)
  exact ⟨dosTerminos a b,hc _ _ ha hb⟩

end
end ReinasMomentos
