import ReinasNewton.Lectura
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

theorem respuestaExacta {F : Perfil} {Y : Caminos} (hf : Fisico F) (hg : Normal F)
    (hy : valida F Y) (b : CorteD) (hn : 0 < n) :
    respuesta b Y n = defectoD F b n := by
  unfold respuesta toma defectoD
  by_cases hd : b.d ∣ n
  · have hb := habilita b hn hd
    obtain ⟨hp,hv⟩ := fotoInicial hf hg hn (hy n hn)
    obtain ⟨hx,hz⟩ := mallaD b F n hb
    rw [dif_pos hb,if_pos hd]
    change vista (b.et hb) (fun i => Real.exp (Y n 0 i) * (Y n (0+1) i - Y n 0 i)) = _
    rw [vistaLineal hn (hy n hn),vista,hv,hx]
    simp only [hp]
    rw [hz]
    ring
  · rw [if_neg hd,dif_neg (fun h => hd h.2.1)]

theorem ciclicaD (b : CorteD) (t : ℝ) (a : ℕ → ℕ → ℝ) (j : ℕ)
    (h : Ciclica (a j)) : Ciclica (recortaD b t a j) := by
  obtain ⟨p,hp,he⟩ := h
  have mul (l : ℕ) : Periodo (a j) (l*p) := by
    intro m
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.succ_mul,← Nat.add_assoc,he,ih]
  refine ⟨b.d*p,Nat.mul_pos (divisorPos b) hp,?_⟩
  intro n
  simp only [recortaD,mul b.d n,← Nat.dvd_add_iff_left (dvd_mul_right b.d p)]

theorem recorteMallaD (b : CorteD) (t : ℝ) (a : ℕ → ℕ → ℝ) (n q : ℕ) :
    sumaMalla (recortaD b t a) q n =
    if b.d ∣ n then t-sumaMalla a q n else 0 := by
  by_cases hd : b.d ∣ n
  · simp only [sumaMalla,recortaD,if_pos hd,sub_div,sum_sub_distrib]
    have h : (∑ i ∈ range (q+1), (if i = 0 then t else 0) / (n:ℝ)^i) = t := by
      rw [sum_eq_single 0]
      · simp
      · intro i _ h; simp [h]
      · simp
    rw [h]
  simp [sumaMalla,recortaD,hd]

theorem planoRespuesta {F : Perfil} {Y : Caminos} (hf : Fisico F) (hg : Normal F)
    (hy : valida F Y) (b : CorteD) : Plano (respuesta b Y) 0 := by
  obtain ⟨A,hA,h⟩ := vistaInicial hf hg hy
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt (A/ε)
  refine ⟨N,?_⟩
  intro n hn hp
  have hreal : (0:ℝ)<n := by exact_mod_cast hp
  rw [sub_zero,abs_mul,abs_of_pos hreal]
  unfold respuesta toma
  split
  · rename_i hb
    rw [vistaLineal hp (hy n hp),abs_sub_comm]
    apply (mul_le_mul_of_nonneg_left (h n hp (b.et hb)) hreal.le).trans
    have h' : A/ε ≤ (n:ℝ) := hN.le.trans (by exact_mod_cast hn)
    rw [show (n:ℝ)*(A/(n:ℝ)^2)=A/n by field_simp; ring]
    exact (div_le_iff₀ hreal).mpr (by linarith only [(div_le_iff₀ he).mp h'])
  simp [he.le]

theorem respuestaD : LeyRespuesta := by
  intro F Y hf hg hy b
  have h := fun n => @respuestaExacta n F Y hf hg hy b
  refine ⟨h,?_⟩
  obtain ⟨a,ha⟩ := (ReinasGanancia.fibra F b.malla b.L hf
    (seccionD b).1 (seccionD b).2).1
  let c := recortaD b (1 - F.resta b.x) a
  have hc (q : ℕ) : Corte (respuesta b Y) c q := by
    refine ⟨fun i hi => ciclicaD b _ a i ((ha q).1 i hi),?_⟩
    obtain ⟨C,N,hC,hw⟩ := (ha q).2
    refine ⟨C,N,hC,?_⟩
    intro n hn hp
    change |respuesta b Y n - sumaMalla (recortaD b (1 - F.resta b.x) a) q n| ≤ _
    rw [h n hp,defectoD,recorteMallaD]
    by_cases hd : b.d ∣ n
    · rw [if_pos hd,if_pos hd,show (1 - F.resta b.x - sumaD F b n) - (1 - F.resta b.x - sumaMalla a q n) = sumaMalla a q n - sumaD F b n by ring,abs_sub_comm]
      exact hw n hn hp
    rw [if_neg hd,if_neg hd,sub_zero,abs_zero];positivity
  obtain ⟨h0,h1,_⟩ := mallaOnce le_rfl (hc 1) (planoRespuesta hf hg hy b)
  exact ⟨a,ha,hc,fun n => ⟨h0 n,h1 n⟩⟩

end
end ReinasNewton
