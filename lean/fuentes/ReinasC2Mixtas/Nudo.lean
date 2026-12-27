import ReinasC2Mixtas.Doble

/-! Artículo 6. Tres identidades fijan una misma casilla. El puerto restante
se conecta por el campo al tercer puerto de un nudo, cuyos otros dos
puertos forman un bucle de campo. -/
namespace ReinasC2Mixtas.Nudo
open Finset Filter Topology ReinasCoste ReinasCoste.Diagrama
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 2500

variable (l F : Fam)

def red : Diagrama where
  q := 2
  dirs := fun i => if i = 0 then univ else if i = 1 then univ.erase l else ∅
  m := 1
  fam := fun k => if k = 0 then F else .R
  puertos := fun k => if k = 0 then 3 else 0
  marca := none
  par := fun v => match v with
    | .sitio 0 G => if G = l then .nudo 0 2 else .sitio 1 G
    | .sitio 1 G => if G = l then v else .sitio 0 G
    | .nudo 0 0 => .nudo 0 1
    | .nudo 0 1 => .nudo 0 0
    | .nudo 0 2 => .sitio 0 l
    | _ => v
  tipo := fun v => if v = .sitio 0 l ∨ v = .nudo 0 0 ∨ v = .nudo 0 1 ∨ v = .nudo 0 2
    then .campo else .identidad

def parFis (T : Tablero) : ℝ :=
  ∑ x : Fin T.n × Fin T.n, (T.x x.1 x.2)^2 *
    ∑ i ∈ T.lineas F, T.d (T.linea l x) (F,i) * T.d (F,i) (F,i)

theorem casos (v : Puerto) : v ∈ (red l F).Puertos ↔
    (∃ G, v = .sitio 0 G) ∨ (∃ G, G ≠ l ∧ v = .sitio 1 G) ∨
    v = .nudo 0 0 ∨ v = .nudo 0 1 ∨ v = .nudo 0 2 := by
  cases v with
  | sitio i G =>
    rw [sitio_mem]
    by_cases hz : i = 0
    · subst i
      simp [red]
    by_cases hu : i = 1
    · subst i
      simp [red]
    simp [red,hz,hu]
  | nudo k t =>
    rw [nudo_mem]
    by_cases h : k = 0
    · subst k
      simp [red]
      omega
    simp [red,h]
  | marca => simp [marca_mem,red]

theorem valido : (red l F).Valido := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    change i < 2 at hi
    have h : (univ : Finset Fam).card = 4 := by decide
    interval_cases i
    · exact Or.inr h
    · exact Or.inl (Doble.tres l)
  · intro i hi
    change 2 ≤ i at hi
    simp [red,show i ≠ 0 by omega,show i ≠ 1 by omega]
  · intro k hk
    change k < 1 at hk
    have hz : k = 0 := by omega
    simp [red,hz]
  · intro k hk
    change 1 ≤ k at hk
    simp [red,show k ≠ 0 by omega]
  · intro G h
    cases h
  · intro v hv
    rcases (casos l F v).mp hv with ⟨G,rfl⟩|⟨G,hG,rfl⟩|rfl|rfl|rfl
    · by_cases hG : G = l
      · subst G
        rw [casos]
        simp [red]
      rw [casos]
      simp [red,hG]
    · rw [casos]
      simp [red,hG]
    all_goals rw [casos]; simp [red]
  · intro v hv
    rw [casos] at hv
    match v with
    | .sitio 0 G => simp at hv
    | .sitio 1 G =>
      simp at hv
      subst G
      simp [red]
    | .sitio (_ + 2) G => exact ⟨rfl,rfl⟩
    | .nudo 0 0 | .nudo 0 1 | .nudo 0 2 => simp at hv
    | .nudo 0 (_ + 3) | .nudo (_ + 1) _ | .marca => exact ⟨rfl,rfl⟩
  · intro v hv
    rcases (casos l F v).mp hv with ⟨G,rfl⟩|⟨G,hG,rfl⟩|rfl|rfl|rfl
    · by_cases hG : G = l <;> simp [red,hG,famP,Puerto.esNudo]
    · simp [red,hG,famP,Puerto.esNudo]
    all_goals simp [red]

theorem conexo : (red l F).Conexo := by
  refine ⟨⟨.sitio 0 l,(casos l F _).mpr (by simp)⟩,?_⟩
  rintro T h ⟨v,hv,hT⟩
  have ex : ∀ a : Fam, ∃ b : Fam, b ≠ a := by decide
  obtain ⟨G,hG⟩ := ex l
  have h0 := h (.sitio 0 G) ((casos l F _).mpr (by simp))
  have h1 := h (.sitio 1 G) ((casos l F _).mpr (by simp [hG]))
  have hs := h (.sitio 0 l) ((casos l F _).mpr (by simp))
  have hn := h (.nudo 0 2) ((casos l F _).mpr (by simp))
  simp [red,Puerto.vertice,hG] at h0 h1 hs hn
  have ht : Vertice.sitio 0 ∈ T := by
    rcases (casos l F v).mp hv with ⟨_,rfl⟩|⟨_,_,rfl⟩|rfl|rfl|rfl <;>
      first | exact hT | exact h1 hT | exact hn hT
  intro w hw
  rcases (casos l F w).mp hw with ⟨_,rfl⟩|⟨_,_,rfl⟩|rfl|rfl|rfl <;>
    first | exact ht | exact h0 ht | exact hs ht

theorem rangoDos : (red l F).rango = 2 := by
  apply Doble.rango l _ rfl
  intro G hG
  simp [Unido,red,(mem_erase.mp hG).1]

theorem antes (G : Fam) : (Puerto.sitio 0 G).orden < (Puerto.nudo 0 2).orden := by
  cases G <;> decide

theorem primero : (red l F).primeros =
    insert (.nudo 0 0) (univ.image (Puerto.sitio 0)) := by
  have ha := ReinasC2Cierre.Pares.Par.antes
  have hb : (Puerto.nudo 0 0).orden < (Puerto.nudo 0 1).orden := by decide
  ext v
  rw [primeros,mem_filter,casos]
  constructor
  · rintro ⟨hv,h⟩
    rcases hv with ⟨G,rfl⟩|⟨G,hG,rfl⟩|rfl|rfl|rfl
    · simp
    · simp [red,hG,not_lt.mpr (ha G G).le] at h
    · simp
    · exact (not_lt.mpr hb.le h).elim
    · exact (not_lt.mpr (antes l).le h).elim
  · simp only [mem_insert,mem_image,mem_univ,true_and]
    rintro (rfl|⟨G,rfl⟩)
    · exact ⟨by simp,hb⟩
    · refine ⟨by simp,?_⟩
      by_cases h : G = l <;> simp [red,h,ha,antes]

theorem costeUno : (red l F).coste = 1 := by
  have hk : (red l F).k = 2 := by
    have he : (red l F).Puertos.filter (fun v =>
        (red l F).tipo v = .campo ∧ v.orden < ((red l F).par v).orden) =
        (red l F).primeros.filter (fun v => (red l F).tipo v = .campo) := by
      ext v
      simp [primeros,and_comm,and_assoc,and_left_comm]
    have hf : (univ.image (Puerto.sitio 0)).filter (fun v => (red l F).tipo v = .campo)
          = {Puerto.sitio 0 l} := by
      ext v
      cases v <;> simp [red]
      exact fun h _ => h.symm
    rw [k,he,primero,filter_insert,hf]
    simp [red]
  have hf : (red l F).f = 1 := by
    rw [f,filter_true_of_mem]
    · simp [red]
    rintro k _ ⟨i,G,t,hi,_,ht,hp⟩
    change i < 2 at hi
    interval_cases i <;> by_cases hG : G = l <;> simp [red,hG] at ht hp
  rw [coste,rangoDos,hk,hf]
  simp [xb,red]


def z : Fin (red l F).q := ⟨0,by change 0 < 2; decide⟩
def u : Fin (red l F).q := ⟨1,by change 1 < 2; decide⟩
def ν : Fin (red l F).m := ⟨0,by change 0 < 1; decide⟩

theorem unico (i : Fin (red l F).m) : i = ν l F := by
  have hi : i.val < 1 := i.isLt
  apply Fin.ext
  change i.val = 0
  omega

theorem sumaNudo (T : Tablero) (g : ℤ → ℝ) :
    (∑ lam ∈ Fintype.piFinset (fun i : Fin (red l F).m => T.lineas ((red l F).fam i)),
      g (lam (ν l F))) = ∑ j ∈ T.lineas F, g j := by
  refine sum_bij (fun lam _ => lam (ν l F)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro lam h
    exact Fintype.mem_piFinset.mp h (ν l F)
  · intro a _ b _ h
    funext i
    rw [unico l F i]
    exact h
  · intro j hj
    refine ⟨fun _ => j,Fintype.mem_piFinset.mpr ?_,rfl⟩
    intro i
    rw [unico l F i]
    exact hj

theorem pares (T : Tablero) (pos : Fin (red l F).q → Fin T.n × Fin T.n)
    (lam : Fin (red l F).m → ℤ) :
    (∏ v ∈ (red l F).primeros, (red l F).entrada T pos lam 0 v) =
      (if pos (z l F) = pos (u l F) then 1 else 0) *
        (T.d (T.linea l (pos (z l F))) (F,lam (ν l F)) *
          T.d (F,lam (ν l F)) (F,lam (ν l F))) := by
  have hinj : Function.Injective (Puerto.sitio 0) := by
    intro a b h
    exact (Puerto.sitio.inj h).2
  rw [primero,prod_insert (by simp),prod_image hinj.injOn,
    ← prod_erase_mul _ _ (mem_univ l)]
  have hid : (∏ G ∈ univ.erase l, (red l F).entrada T pos lam 0 (.sitio 0 G)) =
      -(if pos (z l F) = pos (u l F) then 1 else 0) := by
    rw [← Doble.producto l T (pos (z l F)) (pos (u l F))]
    refine prod_congr rfl ?_
    intro G hG
    simp [entrada,lineaP,red,Puerto.esNudo,(mem_erase.mp hG).1,z,u]
  rw [hid]
  simp [entrada,lineaP,red,Puerto.esNudo,z,u,ν]
  ring


theorem localNudo : (∏ i : Fin (red l F).m, pesoNudo ((red l F).puertos i)) = 1/3 := by
  have h : (univ : Finset (Fin (red l F).m)) = {ν l F} := by
    ext i
    simp only [mem_univ,mem_singleton,true_iff]
    exact unico l F i
  rw [h,prod_singleton]
  change pesoNudo 3 = _
  norm_num [pesoNudo,Nat.factorial]

theorem peso (T : Tablero) : valor T (red l F) = 1/6 * parFis l F T := by
  let g (x : Fin T.n × Fin T.n) (j : ℤ) := T.d (T.linea l x) (F,j) * T.d (F,j) (F,j)
  have h := suma_doble_g T (fun x _ => ∑ j ∈ T.lineas F, g x j)
  have den : 1 / (((red l F).q.factorial : ℝ) * (red l F).m.factorial) = 1/2 := by
    norm_num [red,Nat.factorial]
  unfold valor
  rw [den,show (red l F).lineasMarca T = {0} by rfl]
  simp only [sum_singleton,localNudo,show (red l F).pesoMarca T = 1 by rfl,mul_one,pares]
  change _ = 1/6 * ∑ x : Fin T.n × Fin T.n, (T.x x.1 x.2)^2 * ∑ j ∈ T.lineas F, g x j
  rw [← h,show (1/6:ℝ) = 1/2 * (1/3) by norm_num,mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro pos _
  change _ = (1/3:ℝ) * ((∏ i, T.x (pos i).1 (pos i).2) *
    ((if pos (z l F) = pos (u l F) then 1 else 0) * ∑ j ∈ T.lineas F, g (pos (z l F)) j))
  rw [← sumaNudo l F T (g (pos (z l F)))]
  simp only [mul_sum]
  refine sum_congr rfl ?_
  intro lam _
  unfold g
  ring

theorem porFamilia :
    ∃ t : ℝ, ReinasExistencia.Plano (fun n : ℕ =>
      (n:ℝ)*parFis l F (tableroFis n (ReinasConjunto.tablaRaiz n))) t := by
  obtain ⟨c,K,f,hT,hf⟩ := ReinasPuente.tablasRaiz
  obtain ⟨t,ht⟩ := l4DiagramaDesde c K f ReinasConjunto.tablaRaiz hT hf
    (red l F) (valido l F) (conexo l F)
  refine ⟨6*t,?_⟩
  rw [fc_plano_iff] at ht ⊢
  have h := ht.const_mul 6
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [costeUno,peso]
  norm_num <;> ring

end
end ReinasC2Mixtas.Nudo
