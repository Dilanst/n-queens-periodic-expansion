import ReinasNewton.ClasesMeta

namespace ReinasNewton
open ReinasEquilibrio ReinasEstabilidad ReinasTaylor ReinasGanancia ReinasExistencia
open ReinasAnaliticas ReinasOperador Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {d n : ℕ}

theorem sumaInicialClase (a : Clase d) (hn : n ≤ d) :
    (∑ i ∈ range n, marcaClase a i) = if a.r.val < n then 1 else 0 := by
  have h : (∑ i ∈ range n, marcaClase a i) =
      ∑ i ∈ range n, if i = a.r.val then (1:ℝ) else 0 := by
    refine sum_congr rfl fun i hi => ?_
    rw [marcaClase, Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hn)]
  rw [h]
  simp

theorem cuentaClase (a : Clase d) (n : ℕ) :
    (∑ i ∈ range n, marcaClase a i) = (n:ℝ)/d + bordeClase a n := by
  have hd : 0 < d := a.r.pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let c : ℕ → ℝ := fun m => (∑ i ∈ range m, marcaClase a i) - (m:ℝ)/d
  have hc : Periodo c d := by
    intro m
    unfold c
    rw [Nat.add_comm m d,sum_range_add,sumaInicialClase a le_rfl,if_pos a.r.isLt]
    have per (i : ℕ) : marcaClase a (d+i) = marcaClase a i := by
      rw [Nat.add_comm,marcaClase,marcaClase,Nat.add_mod_right]
    simp only [per, Nat.cast_add,add_div,div_self hd'.ne']
    ring
  have h : c n = c (n%d) := by
    have hh := repeticionMalla hc (n/d) (n%d)
    rw [Nat.mul_comm (n/d), Nat.mod_add_div] at hh
    exact hh
  unfold c at h
  rw [sumaInicialClase a (Nat.mod_lt n hd).le] at h
  unfold bordeClase
  linarith only [h]

theorem periodoBorde (a : Clase d) : ReinasAnaliticas.Minimo (bordeClase a) d := by
  have hd : 0 < d := a.r.pos
  refine ⟨hd,fun n => by simp only [bordeClase, Nat.add_mod_right],?_⟩
  intro m hm
  have h0 : bordeClase a m = 0 := by simpa [bordeClase] using hm 0
  unfold bordeClase at h0
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  by_cases h : a.r.val < m % d
  · rw [if_pos h, sub_eq_zero] at h0
    have hlt : ((m%d:ℕ):ℝ) < d := by exact_mod_cast Nat.mod_lt m hd
    exact ((div_lt_one hd').mpr hlt).ne h0.symm |>.elim
  · rw [if_neg h, sub_eq_zero, eq_comm, div_eq_zero_iff] at h0
    have he := h0.resolve_right hd'.ne'
    exact Nat.dvd_of_mod_eq_zero (by exact_mod_cast he)

theorem bordeDeUna (a : Clase d) : coefClases (fun _ : Unit => a) 1 = bordeClase a := by
  funext n
  unfold coefClases
  rw [sum_eq_single_of_mem (univ : Finset Unit) (mem_powerset.mpr (Subset.refl _))]
  · simp
  · intro s _ hs
    have lt : s.card < (univ : Finset Unit).card := card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hs⟩)
    have ne : s.card ≠ 1 := ne_of_lt (by simpa using lt)
    rw [if_neg ne]

theorem leyBordeClase : LeyBordeClase := by
  refine ⟨fun a => ⟨periodoBorde a,bordeDeUna a⟩,?_⟩
  intro eje n
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> norm_num [bordeClase,h]

theorem unaClase (a : Clase d) {x : Tabla n} (hx : Exacta x) (hn : 0 < n) :
    (∑ u : Fin n × Fin n, leeClase a u * p x u.1 u.2) / (n:ℝ)^2 =
      1/(d:ℝ) + bordeClase a n / (n:ℝ) := by
  have he : (∑ u : Fin n × Fin n, leeClase a u * p x u.1 u.2) =
      (∑ i ∈ range n, marcaClase a i) * (n:ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (marcaClase a)]
    cases h : a.columna
    · rw [Fintype.sum_prod_type]
      simp only [leeClase,h,Bool.false_eq_true,if_false,← mul_sum,hx.r,sum_mul]
    · rw [Fintype.sum_prod_type_right]
      simp only [leeClase,h,if_true,← mul_sum,hx.c,sum_mul]
  rw [he,cuentaClase]
  have hd : (0:ℝ) < d := by exact_mod_cast a.r.pos
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

variable {β : Type} [Fintype β] [DecidableEq β]

theorem valorRedClases (a : β → Clase d) {X : ∀ n, Tabla n} (hx : Exacta (X n)) (hn : 0 < n) :
    redClases a (fun m => p (X m)) n =
      ∏ i, (1 / (d:ℝ) + bordeClase (a i) n / (n:ℝ)) := by
  let f (i : β) (u : Fin n × Fin n) := leeClase (a i) u * p (X n) u.1 u.2
  calc
    _ = (∑ z : β → Fin n × Fin n, ∏ i, f i (z i)) / (n:ℝ)^(2 * Fintype.card β) := by
      simp only [redClases,normalizada,red,leeCasillas,pesoClases,f,prod_mul_distrib]
    _ = ∏ i, ((∑ u, f i u) / (n:ℝ)^2) := by
      rw [prod_div_distrib, Fintype.prod_sum (κ:=fun _ => Fin n × Fin n) f,
        prod_const, card_univ,pow_mul]
    _ = _ := prod_congr rfl (fun i _ => unaClase (a i) hx hn)

theorem periodoCoefClases (a : β → Clase d) (j : ℕ) : Periodo (coefClases a j) d := by
  intro n
  simp only [coefClases,bordeClase,Nat.add_mod_right]

theorem iniciaCoefClases (a : β → Clase d) (n : ℕ) :
    coefClases a 0 n = (1 / (d:ℝ)) ^ Fintype.card β := by
  unfold coefClases
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  · intro s _ hs
    rw [if_neg (mt card_eq_zero.mp hs)]

/-- El producto finito tiene grado a lo sumo el número de casillas.
En una precisión mayor se añaden ceros. -/
theorem desarrollaClases (a : β → Clase d) {q : ℕ} (hq : Fintype.card β ≤ q) (n : ℕ) :
    sumaMalla (coefClases a) q n =
      ∏ i, (1 / (d:ℝ) + bordeClase (a i) n / (n:ℝ)) := by
  unfold sumaMalla coefClases
  simp only [Finset.sum_div]
  rw [sum_comm]
  have perm (i : β) : 1 / (d:ℝ) + bordeClase (a i) n / (n:ℝ) =
      bordeClase (a i) n / (n:ℝ) + 1 / (d:ℝ) := add_comm _ _
  simp_rw [perm]
  rw [prod_add]
  apply sum_congr rfl
  intro s _
  have hs : s.card ∈ range (q+1) := mem_range.mpr (Nat.lt_succ_of_le (s.card_le_univ.trans hq))
  rw [sum_eq_single_of_mem s.card hs]
  · rw [if_pos rfl,prod_div_distrib (s:=s),prod_const (s:=s)]
    ring
  · intro i _ hi
    rw [if_neg (Ne.symm hi),zero_div]

theorem corteExactoClases (hd : 0 < d) (a : β → Clase d) {X : ∀ n, Tabla n}
    (hx : ∀ n ≥ 128, Exacta (X n)) (q : ℕ) :
    Corte (redClases a (fun n => p (X n))) (coefClases a) q := by
  apply truncacionCorte (q:=max (Fintype.card β) q) _ (le_max_right _ _)
  refine ⟨fun j _ => ⟨d,hd,periodoCoefClases a j⟩,0,128,le_rfl,?_⟩
  intro n hn hp
  dsimp only
  rw [valorRedClases a (hx n hn) hp,desarrollaClases a (le_max_left _ _) n]
  simp

/-- Los centros (i+1/2)/n están todos en el intervalo abierto (0,1). -/
def centrosClase : Malla := ⟨0,2,2,1,by decide,by decide⟩

theorem constanteCentros (c : ℝ) (hn : 0 < n) :
    centrosClase.suma (fun _ => c) n = c := by
  have hc : centrosClase.cuenta n = n := by
    simp only [centrosClase,Malla.cuenta,Malla.ini,Malla.fin]
    omega
  rw [Malla.suma,hc,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀]
  exact_mod_cast hn.ne'

theorem piezaBorde (q : ℕ) (c : ℝ) {b : ℕ → ℝ} (hb : Ciclica b) :
    Piezas q (fun n => centrosClase.suma (fun _ => c) n + b n / n) := by
  let g : Bool → ℕ → ℝ := fun i =>
    if i then centrosClase.suma (fun _ => c) else fun n => b n / n
  have h (i : Bool) (_ : i ∈ univ) : Piezas q (g i) := by
    cases i
    · exact Piezas.punto _ hb
    · exact Piezas.tramo centrosClase _ _ (ReinasTaylor.uniforme (by norm_num
        [centrosClase,Malla.iz,Malla.de]) (ReinasTaylor.constante _ _ c _))
  simpa only [Fintype.sum_bool,g,if_true,Bool.false_eq_true,if_false] using
    (Piezas.suma univ g h)

/-- La hoja de grado i aporta el punto de peso periódico a(i+1,n)/n.
La última hoja no aporta ese punto. Así se usa exactamente el corte dado. -/
theorem ramaConstante : LeyRamaConstante := by
  intro F f a q c hc h0
  let b (i : ℕ) : ℕ → ℝ := if i < q then a (i+1) else fun _ => 0
  let t (i : ℕ) := if i = 0 then c else (0:ℝ)
  let g := fun i (n : ℕ) => centrosClase.suma (fun _ => t i) n + b i n / n
  have hb (i : ℕ) : Ciclica (b i) := by
    unfold b
    split
    · exact hc.1 _ (by omega)
    · exact ⟨1,one_pos,fun _ => rfl⟩
  have eq (n : ℕ) (hn : 0 < n) : sumaMalla g q n = sumaMalla a q n := by
    have principal : (∑ i ∈ range (q+1), t i / (n:ℝ)^i) = c := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos q))]
      · simp [t]
      · intro i _ hi
        simp [t,hi]
    have cola : (∑ i ∈ range (q+1), b i n / n / (n:ℝ)^i) =
        ∑ i ∈ range q, a (i+1) n / (n:ℝ)^(i+1) := by
      rw [sum_range_succ]
      have bz : b q n = 0 := by simp [b]
      rw [bz,zero_div,zero_div,add_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [show b i = a (i+1) by simp only [b,if_pos (mem_range.mp hi)],div_div,pow_succ']
    unfold sumaMalla
    simp only [g, constanteCentros _ hn,add_div,sum_add_distrib,principal,cola]
    rw [sum_range_succ' (fun i => a i n / (n:ℝ)^i),h0,pow_zero,div_one,add_comm]
  apply ReinasOperador.Rama.paso g
  · obtain ⟨C,N,hC,hN⟩ := hc.2
    refine ⟨C,N,hC,?_⟩
    intro n hn hp
    dsimp only
    rw [eq n hp]
    exact hN n hn hp
  · intro i _
    exact ReinasOperador.Rama.anterior (Ramas.hoja (Hojas.lista (piezaBorde _ _ (hb i))))

omit [DecidableEq β] in
theorem pesoClasesAcotado (a : β → Clase d) (n : ℕ) (z : β → Fin n × Fin n) :
    |pesoClases a n z| ≤ 1 := by
  unfold pesoClases
  rw [Finset.abs_prod]
  refine prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => ?_)
  have una (u : Clase d) (j : ℕ) : |marcaClase u j| ≤ 1 := by
    unfold marcaClase
    split <;> simp
  exact una (a i) _

theorem tamClases (β : Type) [Fintype β] [DecidableEq β] (n : ℕ) :
    ((univ : Finset (β → Fin n × Fin n)).card:ℝ) ≤ 1 * (n:ℝ)^(2 * Fintype.card β) := by
  simp only [card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_mul,one_mul,pow_mul,sq,le_refl]

theorem cortesClases : LeyCortesClases := by
  intro F X Y hf hn hX d hd β inst dec a U
  have ex (n : ℕ) (h : 128 ≤ n) := (hX n h).1
  have cu (q : ℕ) : Corte U (coefClases a) q := corteExactoClases hd a ex q
  have ru (q : ℕ) : ReinasOperador.Rama F q U :=
    ramaConstante (cu q) (iniciaCoefClases a)
  refine ⟨periodoCoefClases a,iniciaCoefClases a,fun n h =>
    valorRedClases a (ex n h) (by omega),fun q => ⟨cu q,ru q⟩,?_⟩
  intro k q hq V
  obtain ⟨_,_,hk⟩ := redesCortas hf hn
  obtain ⟨_,_,hr⟩ := hk k
  have paso := hr (ι:=fun n => β → Fin n × Fin n) (S:=fun _ => univ)
    (w:=pesoClases a) (X:=X) (Y:=Y) (d:=2 * Fintype.card β) (M:=128)
    (univ : Finset β) (fun _ z i => z i) zero_le_one zero_le_one
    (fun n h _ => hX n h) (fun n _ _ => tamClases β n)
    (fun n _ _ z _ => pesoClasesAcotado a n z) q hq
  exact ⟨(paso.2.2.2 (coefClases a)).mpr (cu q),paso.2.2.1.mpr (ru q)⟩

/-- Los mismos datos físicos sirven para todos los módulos, todos los
números de casillas y todas las precisiones permitidas por la iteración. -/
theorem clasesFisicas : LeyClasesFisicas := by
  obtain ⟨F,X,Y,_,hf,hn,_,_,h,_,_⟩ := entrega
  have hs (n : ℕ) (hp : 128 ≤ n) :
      Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n) := by
    obtain ⟨hx,hg,hy,_⟩ := h n hp
    exact ⟨hx,hg,hy⟩
  exact ⟨F,X,Y,hf,hn,hs,cortesClases hf hn hs⟩

end
end ReinasNewton
