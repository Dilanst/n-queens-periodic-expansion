import ReinasMomentos.MallaAltaMeta
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset
noncomputable section
set_option maxHeartbeats 950000

open ReinasGanancia

variable {n p : ℕ} {M : ℝ} {w : ℕ → ℝ} {L R : ℝ → Campos} {f : ℝ → ℝ → ℝ}

theorem filaAltaS (hp : 1 ≤ p) (hw : PesosEuler p w) (h : DosLadosS f p M L R) (i : Fin n) :
    |centroS (f (medio i)) n - ∑ j ∈ range (p+1), saltoS L R w j (medio i)/(n:ℝ)^j| ≤
      5*carga p w*M/(n:ℝ)^(p+1) := by
  have hn := i.pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi := limitesS i
  have hh : (1/2:ℝ)/n ≤ 1/n := div_le_div_of_nonneg_right (by norm_num) hn'.le
  have hl := recinto (m:=primeroS i) (h.iz _ hi) hw hp hn hi.1.le
    (0+(1/2)/n) (by positivity) (by simpa using hh)
    (by change medio i ≤ centroNatS n (primeroS i); rw [inicioS]; exact le_add_of_nonneg_right (by positivity))
    (by change centroNatS n (primeroS i) - medio i ≤ _; rw [inicioS, add_sub_cancel_left])
  have hr := recinto (m:=segundoS i) (h.de _ hi) hw hp hn hi.2.le
    (medio i + 1/n) (le_add_of_nonneg_right (by positivity)) (by rw [add_sub_cancel_left])
    (by rw [salidaS]; exact le_add_of_nonneg_right (by positivity))
    (by rw [salidaS]; linarith only [hh])
  have he : (0:ℝ)+(1/2)/n+(primeroS i:ℝ)/n = medio i + 1/n := inicioS i
  rw [he,reagrupar _ _ _ _ _ _ hn,reagrupar _ _ _ _ _ _ hn] at hl
  rw [salidaS,reagrupar _ _ _ _ _ _ hn,reagrupar _ _ _ _ _ _ hn] at hr
  rw [sumaFilaS i (h.pesoIz _ hi) (h.pesoDe _ hi)]
  simp only [centroNatS,saltoS,add_div,sub_div,sum_add_distrib,sum_sub_distrib]
  rw [abs_le] at hl hr ⊢
  constructor
  · linear_combination hl.1 + hr.1
  · linear_combination hl.2 + hr.2

theorem altaS : LeyAltaS := by
  intro p M w L R f hp hw h g
  have hc : 0 ≤ carga p w := sum_nonneg fun _ _ => abs_nonneg _
  have he : 0 ≤ 5*carga p w*M := mul_nonneg (by positivity) h.noNeg
  have hb (n : ℕ) (hn : 0 < n) :
      |cuadradoS f n - sumaMalla g p n| ≤ 5*carga p w*M/(n:ℝ)^(p+1) := by
    have hs := fibras (ι:=Fin) (fun _ => univ) 1 p 0 (5*carga p w*M) 1
      (fun n i => centroS (f (medio i)) n)
      (fun j _ i => saltoS L R w j (medio i)) he zero_le_one
      (fun _ _ _ => by simp) (fun _ _ _ i _ => filaAltaS hp hw h i) n (Nat.zero_le _) hn
    simpa only [cuadradoS,sumaMalla, centroS, g,normalizada,pow_one,one_mul] using hs
  exact ⟨hb,fun P hg => .paso g ⟨_,0,he,fun n _ hn => hb n hn⟩ hg⟩

theorem sumaMismoS (a : ℝ → ℝ) : centrosClase.suma a = centroS a := by
  funext m
  have hc : centrosClase.cuenta m = m := by
    simp only [centrosClase,Malla.cuenta,Malla.ini,Malla.fin]
    omega
  have hz : centrosClase.ini m = 0 := by
    simp only [centrosClase,Malla.ini]
    omega
  rw [Malla.suma,hc,Malla.inicio,hz,desdoblaS]
  simp only [centrosClase,centroNatS,Int.cast_zero,Int.cast_one,Int.cast_ofNat,zero_add]

theorem lisaS : LeyLisaS := by
  intro p M w L R f hp hw h hj
  have result (P : Perfil) : ReinasOperador.Rama P p (cuadradoS f) := by
    apply (altaS hp hw h).2
    intro j hle
    obtain ⟨C,hC⟩ := hj j hle
    have hc : Uniforme (p-j+1) centrosClase.iz centrosClase.de C (saltoS L R w j) := by
      simpa [Malla.iz,Malla.de,centrosClase] using hC
    have hh := Piezas.tramo centrosClase _ _ hc
    rw [sumaMismoS] at hh
    exact .anterior (.hoja (.lista hh))
  obtain ⟨P,_,_,hP,_⟩ := ReinasEstabilidad.casoFisico
  exact ⟨result,ReinasOperador.rama hP (result P)⟩

end
end ReinasMomentos

