import ReinasGanancia.Partir
import ReinasGanancia.Ganancia
import ReinasGanancia.Cartas
import ReinasGanancia.Rayos
import ReinasGanancia.Compuerta
import ReinasGanancia.Fronteras

namespace ReinasGanancia
open Set ReinasTaylor

theorem partir : LeyPartir := partirCon (refinaCon ordenRayo)
theorem partirTres : LeyPartirTres := partirTresCon partir cajaRayos
theorem cartaFila : LeyCartaFila := cartaFilaCon ganaTri
theorem cartaColumna : LeyCartaColumna := cartaColumnaCon ganaTri
theorem cartaResta : LeyCartaResta := cartaRestaCon ganaTri
theorem cartaSuma : LeyCartaSuma := cartaSumaCon ganaTri

variable {m p : ℕ} {P : Perfil}

theorem ejePar (m : ℕ) (a b : ℝ) : Par m a b (fun _ => 0) (fun _ => 1) :=
  ⟨by simpa using rayoConst (m := m) 0, by simpa using rayoConst (m := m) 1,
    fun _ _ => zero_le_one⟩

theorem subeFila (hp : Fisico P) (hm : 0 < m) (hn : Nivel m p P) :
    Campo (12*m) (p+1) 0 1 P.fila := by
  intro a b ha hab hb hl
  have hpar := ejePar m a b
  have c : ∃ B, Cero ((0:ℤ):ℝ) ((1:ℤ):ℝ) B P.fila := by simpa using hp.r
  refine compuerta ha hab hb hpar.le (fun _ _ => rfl) (fun _ _ => rfl) c hp.fila ?_
  intro G hg
  refine partirTres hm hab hl hpar (by decide : (0:ℤ) < 1) (fronteraY hm) hn.columna ?_
    (by decide : (-1:ℤ) < 1) (fronteraMenos hm) hn.resta ?_
    (by decide : (0:ℤ) < 2) (fronteraMas hm) hn.suma ?_ hg (cartaFila p P)
  all_goals
    intro x hx y hy
    simp only [Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,mem_Icc] at ha hb hx hy ⊢
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem fronteraCambio (hm : 0 < m) : Borde m (fun y x => x+y) := by
  rw [show (fun y x : ℝ => x+y) = (fun y x => y+x) by funext y x; exact add_comm x y]
  exact fronteraMas hm

theorem subeColumna (hp : Fisico P) (hm : 0 < m) (hn : Nivel m p P) :
    Campo (12*m) (p+1) 0 1 P.columna := by
  intro a b ha hab hb hl
  have hpar := ejePar m a b
  have c : ∃ B, Cero ((0:ℤ):ℝ) ((1:ℤ):ℝ) B P.columna := by simpa using hp.c
  refine compuerta ha hab hb hpar.le (fun _ _ => rfl) (fun _ _ => rfl) c hp.columna ?_
  intro G hg
  refine partirTres hm hab hl hpar (by decide : (0:ℤ) < 1) (fronteraY hm) hn.fila ?_
    (by decide : (-1:ℤ) < 1) (fronteraResta hm) hn.resta ?_
    (by decide : (0:ℤ) < 2) (fronteraCambio hm) hn.suma ?_ hg (cartaColumna p P)
  all_goals
    intro x hx y hy
    simp only [Int.cast_zero,Int.cast_one,Int.cast_neg,Int.cast_ofNat,mem_Icc] at ha hb hx hy ⊢
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem subeResta (hp : Fisico P) (hm : 0 < m) (hn : Nivel m p P) :
    Campo (12*m) (p+1) (-1) 1 P.resta := by
  intro a b ha hab hb hl
  have h0 := (ejePar m a b).ini
  have h1 := (ejePar m a b).fin
  have hr : Rayo m (fun x => -x) := by
    simpa using rayoUnidad (m := m) (-1) 0 (by decide) (by decide)
  have hs : Rayo m (fun x => 1-x) := by
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg,add_comm] using
      rayoUnidad (m := m) (-1) 1 (by decide) (by decide)
  obtain ⟨u,hu,eu⟩ := rayoMax hm hl h0 hr
  obtain ⟨v,hv,ev⟩ := rayoMin hm hl h1 hs
  have hpar : Par m a b u v := by
    refine ⟨hu,hv,?_⟩
    intro x hx
    rw [eu x hx,ev x hx]
    norm_num at ha hb
    apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]
  have c : ∃ B, Cero ((-1:ℤ):ℝ) ((1:ℤ):ℝ) B P.resta := by simpa using hp.d
  refine compuerta ha hab hb hpar.le eu ev c hp.resta ?_
  intro G hg
  refine partirTres hm hab hl hpar (by decide : (0:ℤ) < 1) (fronteraMas hm) hn.fila ?_
    (by decide : (0:ℤ) < 1) (fronteraY hm) hn.columna ?_
    (by decide : (0:ℤ) < 2) (fronteraDoble hm) hn.suma ?_ hg (cartaResta p P)
  all_goals
    intro x hx y hy
    rw [eu x hx,ev x hx] at hy
    simp only [mem_Icc,max_le_iff,le_min_iff,Int.cast_zero,Int.cast_one,Int.cast_ofNat] at hy ⊢
    constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]

theorem subeSuma (hp : Fisico P) (hm : 0 < m) (hn : Nivel m p P) :
    Campo (12*m) (p+1) 0 2 P.suma := by
  intro a b ha hab hb hl
  have h0 := (ejePar m a b).ini
  have h1 := (ejePar m a b).fin
  have hr : Rayo m (fun x => x-1) := by
    simpa [sub_eq_add_neg] using rayoUnidad (m := m) 1 (-1) (by decide) (by decide)
  have hs : Rayo m (fun x => x) := by
    simpa using rayoUnidad (m := m) 1 0 (by decide) (by decide)
  obtain ⟨u,hu,eu⟩ := rayoMax hm hl h0 hr
  obtain ⟨v,hv,ev⟩ := rayoMin hm hl h1 hs
  have hpar : Par m a b u v := by
    refine ⟨hu,hv,?_⟩
    intro x hx
    rw [eu x hx,ev x hx]
    norm_num at ha hb
    apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]
  have c : ∃ B, Cero ((0:ℤ):ℝ) ((2:ℤ):ℝ) B P.suma := by simpa using hp.s
  refine compuerta ha hab hb hpar.le eu ev c hp.suma ?_
  intro G hg
  refine partirTres hm hab hl hpar (by decide : (0:ℤ) < 1) (fronteraMenos hm) hn.fila ?_
    (by decide : (0:ℤ) < 1) (fronteraY hm) hn.columna ?_
    (by decide : (-1:ℤ) < 1) (fronteraInversa hm) hn.resta ?_ hg (cartaSuma p P)
  all_goals
    intro x hx y hy
    rw [eu x hx,ev x hx] at hy
    simp only [mem_Icc,max_le_iff,le_min_iff,Int.cast_zero,Int.cast_one,Int.cast_neg] at hy ⊢
    constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]

theorem avance : LeyAvance := by
  intro m p P hp hm hn
  exact ⟨subeFila hp hm hn,subeColumna hp hm hn,subeResta hp hm hn,subeSuma hp hm hn⟩

theorem inicia {L R : ℤ} {f : ℝ → ℝ} (h : ∃ B, Cero (L:ℝ) R B f) : Campo 1 0 L R f := by
  intro a b ha _ hb _
  obtain ⟨B,hB⟩ := h
  have tr (x : ℝ) (hx : x ∈ Icc a b) : x ∈ Icc (L:ℝ) R := ⟨ha.trans hx.1,hx.2.trans hb⟩
  exact ⟨B,hB.1,fun x hx => hB.2.1 x (tr x hx),
    fun x hx y hy => hB.2.2 x (tr x hx) y (tr y hy)⟩

/-- La malla es suficiente, no se afirma que sea mínima. -/
theorem regularidad : LeyRegularidad := by
  intro P h p
  induction p with
  | zero =>
    rw [pow_zero]
    exact ⟨inicia (by simpa using h.r),inicia (by simpa using h.c),
      inicia (by simpa using h.d),inicia (by simpa using h.s)⟩
  | succ k ih =>
    rw [pow_succ']
    exact avance h (by positivity) ih

end ReinasGanancia
